-- Prove2me | solution 1 for GlobalTheory.DRFil.filtered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:04:17.445566+00:00
-- url     : https://prove2.me/submissions/8b2828bc-e5d8-41a2-bf59-3498a6debe29

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_fb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CLTateInvariantsFiniteExtensionMem
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_66.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriodsStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
import Theorems.hex_e3.hex_af.Thm_GlobalTheory_DRFil_exists_rep_of_mem_span
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_DRFil_step
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.DRFil
variable {G B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
  (σ : G → B →+* B) (ρ : G → M →+ M) (F : ℤ → AddSubgroup B) (FM : ℤ → AddSubgroup M)
namespace GlobalTheory.DRFil
theorem _root_.solution
    (hρ : ∀ g (b : B) (m : M), ρ g (b • m) = σ g b • ρ g m)
    (hmul : ∀ a b x y, x ∈ F a → y ∈ F b → x * y ∈ F (a + b))
    (hsmul : ∀ a b x y, x ∈ F a → y ∈ FM b → x • y ∈ FM (a + b))
    (hFG : ∀ g a x, x ∈ F a → σ g x ∈ F a)
    (hMG : ∀ g a x, x ∈ FM a → ρ g x ∈ FM a)
    (hinv : ∀ a b, b ∈ F a → b ∉ F (a + 1) → ∃ β ∈ F (-a), β * b - 1 ∈ F 1)
    (hT : ∀ n e, e ∈ F n → (∀ g, σ g e - e ∈ F (n + 1)) →
      ∃ κ ∈ F 0, (∀ g, σ g κ = κ) ∧ (n ≠ 0 → κ = 0) ∧ e - κ ∈ F (n + 1))
    (hFa : Antitone F) (hMa : Antitone FM) (hFe : ∀ x, ∃ a, x ∈ F a) (hMe : ∀ x, ∃ a, x ∈ FM a)
    (a : ℤ) (y : M) (hy : y ∈ FM a) (m : ℕ) (b : Fin m → B) (d : Fin m → M)
    (hd : ∀ i g, ρ g (d i) = d i) (hsum : y = ∑ i, b i • d i) :
    ∃ (m : ℕ) (k : Fin m → ℤ) (b : Fin m → B) (d : Fin m → M),
      (∀ i, (∀ g, ρ g (d i) = d i) ∧ d i ∈ FM (k i) ∧ b i ∈ F (a - k i)) ∧ y = ∑ i, b i • d i := by
  apply exists_rep_of_mem_span
  choose k hk using fun i => hMe (d i)
  choose r hr using fun i => hFe (b i)
  obtain ⟨c₀, hc₀⟩ := (Set.finite_range fun i => r i + k i).bddBelow
  have hle : min c₀ a ≤ a := min_le_right _ _
  have key : ∀ c, min c₀ a ≤ c → c ≤ a → y ∈ Submodule.span ℤ (gens ρ F FM c) := by
    intro c hc
    induction c, hc using Int.le_induction with
    | base =>
      intro _
      rw [hsum]
      refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨k i, b i, d i, hd i, hk i, ?_, rfl⟩
      refine hFa ?_ (hr i)
      have h1 : c₀ ≤ r i + k i := hc₀ ⟨i, rfl⟩
      have h2 := min_le_left c₀ a
      omega
    | succ c hc ih =>
      intro hca
      obtain ⟨m', k', b', d', h, e⟩ := exists_rep_of_mem_span ρ F FM (ih (by omega))
      rw [e]
      exact step σ ρ F FM hρ hmul hsmul hFG hMG hinv hT k' d' (fun i => (h i).1) (fun i => (h i).2.1) c _
        Finset.univ rfl b' (fun i _ => (h i).2.2) (e ▸ hMa hca hy)
  exact key a hle le_rfl
end GlobalTheory.DRFil
