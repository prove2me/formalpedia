-- Prove2me | solution 1 for GlobalTheory.Published.JacquetShalikaRigidity.unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:50:11.060177+00:00
-- url     : https://prove2.me/submissions/23fe7adf-7b7b-497d-bee6-7ffbe3d6bf9e

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Theorems.hex_8e.hex_aa.Thm_GlobalTheory_CuspRep_CG_twist_injective
import Theorems.hex_68.hex_e6.Thm_GlobalTheory_CuspRep_CG_exponent_unique
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.LFun
open GlobalTheory GlobalTheory.Published
open GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
open GlobalTheory.Published.JacquetShalikaRigidity
namespace GlobalTheory.Published.JacquetShalikaRigidity
theorem _root_.solution (h : JacquetShalikaRigidity) {ι κ : Type} [Fintype ι] [Fintype κ] {m : ι → ℕ} {m' : κ → ℕ}
    (π : ∀ i, CG E (m i)) (π' : ∀ j, CG E (m' j)) (hm : ∀ i, 1 ≤ m i) (hm' : ∀ j, 1 ≤ m' j)
    (hu : ∀ i, (π i).IsUnitary) (hu' : ∀ j, (π' j).IsUnitary) (ν : ℝ → HChar E) (hν : ∀ s, (ν s).IsAbsPow s)
    (t : ι → ℝ) (t' : κ → ℝ)
    (hw : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, ∃ (B : ι → Multiset ℂˣ) (B' : κ → Multiset ℂˣ),
      (∀ i, ((π i).twist (ν (t i))).HasSat w (B i)) ∧ (∀ j, ((π' j).twist (ν (t' j))).HasSat w (B' j)) ∧
        ∑ i, B i = ∑ j, B' j) :
    ∃ s : ι ≃ κ, ∀ i, (⟨m i, π i⟩ : Σ a, CG E a) = ⟨m' (s i), π' (s i)⟩ ∧ t i = t' (s i) := by
  obtain ⟨s, hs⟩ := h E ι κ m m' _ _ hm hm' hw
  refine ⟨s, fun i => ?_⟩
  have key : ∀ {a b : ℕ} (σ : CG E a) (σ' : CG E b) (x y : ℝ), 1 ≤ a → σ.IsUnitary → σ'.IsUnitary →
      (⟨a, σ.twist (ν x)⟩ : Σ a, CG E a) = ⟨b, σ'.twist (ν y)⟩ → (⟨a, σ⟩ : Σ a, CG E a) = ⟨b, σ'⟩ ∧ x = y := by
    intro a b σ σ' x y ha h1 h2 e
    obtain rfl : a = b := (Sigma.mk.inj e).1
    have e' := eq_of_heq (Sigma.mk.inj e).2
    obtain rfl := CG.exponent_unique ha h1 h2 (hν x) (hν y) e'
    exact ⟨congrArg _ (CG.twist_injective _ e'), rfl⟩
  exact key _ _ _ _ (hm i) (hu i) (hu' _) (hs i)
end GlobalTheory.Published.JacquetShalikaRigidity
