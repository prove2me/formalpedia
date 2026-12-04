-- Prove2me | solution 1 for GlobalTheory.Orb.hasOrbInt_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:31.460988+00:00
-- url     : https://prove2.me/submissions/a8663f4e-0d68-40a5-bc5d-4b40b8bce6a6

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_9c.hex_6d.Thm_GlobalTheory_Orb_hasOrbInt_tensor_of_hasOrbInt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_arch
import Theorems.hex_38.hex_65.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_loc
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_89.hex_c0.Thm_GlobalTheory_Orb_IsProperOrbit_hasOrbInt
import Theorems.hex_85.hex_e6.Thm_GlobalTheory_Orb_restrGroup_cent
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
open GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L]
  {μa : ∀ w, Measure (GArch σ J w)} {μf : ∀ v, Measure (GLoc σ J v)} {μ : Measure (GAd σ J)} {γ : GAd σ J}
  {dta : ∀ w, Measure (cent (projArch σ J w γ))} {dtf : ∀ v, Measure (cent (proj σ J v γ))} {dt : Measure (cent γ)}
  {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
namespace GlobalTheory.Orb
theorem _root_.solution (hμ : IsRestrictedProd σ J L μa μf μ) (hdt : IsCentProd L γ dta dtf dt)
    [∀ w, (dta w).IsMulRightInvariant] [∀ v, (dtf v).IsMulRightInvariant]
    (hfa : ∀ w, Continuous (fa w) ∧ HasCompactSupport (fa w)) (hff : IsFinFamily σ J L ff)
    (hK : ∀ᶠ v in cofinite, {x | x⁻¹ * proj σ J v γ * x ∈ stabLoc σ J L v} =
      (cent (proj σ J v γ) : Set (GLoc σ J v)) * (stabLoc σ J L v : Set (GLoc σ J v)))
    (ha : ∀ w, IsProperOrbit (cent (projArch σ J w γ)) (projArch σ J w γ) ∨
      ∃ c, HasOrbInt (μa w) (projArch σ J w γ) (dta w) (fa w) c)
    (hf : ∀ v, IsProperOrbit (cent (proj σ J v γ)) (proj σ J v γ) ∨
      ∃ c, HasOrbInt (μf v) (proj σ J v γ) (dtf v) (ff v) c) :
    dt.IsMulRightInvariant ∧
    (∀ w, HasOrbInt (μa w) (projArch σ J w γ) (dta w) (fa w) (orbInt (μa w) (projArch σ J w γ) (dta w) (fa w))) ∧
    (∀ v, HasOrbInt (μf v) (proj σ J v γ) (dtf v) (ff v) (orbInt (μf v) (proj σ J v γ) (dtf v) (ff v))) ∧
    (∀ᶠ v in cofinite, orbInt (μf v) (proj σ J v γ) (dtf v) (ff v) = 1) ∧
    HasOrbInt μ γ dt (tensor σ J fa ff) ((∏ w, orbInt (μa w) (projArch σ J w γ) (dta w) (fa w)) *
      ∏ᶠ v, orbInt (μf v) (proj σ J v γ) (dtf v) (ff v)) := by
  have := hμ.haar_arch
  have := hμ.haar_loc
  have := hdt.1
  have := hdt.2.1
  have : LocallyCompactSpace (cent γ) := (isClosed_cent _).locallyCompactSpace
  have : ∀ w, LocallyCompactSpace (cent (projArch σ J w γ)) := fun _ => (isClosed_cent _).locallyCompactSpace
  have ha' := fun w => (ha w).elim (fun h => h.hasOrbInt (dh := μa w) (dt := dta w) (hfa w).1 (hfa w).2)
    fun ⟨_, h⟩ => ⟨h.1, rfl⟩
  have hf' := fun v => (hf v).elim
    (fun h => h.hasOrbInt (dh := μf v) (dt := dtf v) (hff.1 v).1.continuous (hff.1 v).2) fun ⟨_, h⟩ => ⟨h.1, rfl⟩
  exact ⟨IsHaarProd.isMulRightInvariant hdt (restrGroup_cent L γ), ha', hf',
    hasOrbInt_tensor_of_hasOrbInt hμ hdt hff.2 hK ha' hf'⟩
end GlobalTheory.Orb
