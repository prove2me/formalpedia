-- Prove2me | solution 1 for UpperTheory.V.PropA.dualUnip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:38:35.487643+00:00
-- url     : https://prove2.me/submissions/195a2b4c-ae47-4d48-95ad-8aca95aa10bc

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_b0.hex_d1.Def_Formalism_GaloisCohomology_Statement
import Definitions.hex_ac.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DualDiv
import Definitions.hex_fe.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_TorsFin
import Definitions.hex_9a.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_DualUnip
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_78.hex_b9.Thm_UpperTheory_V_PropA_dualDiv
import Theorems.hex_85.hex_63.Thm_UpperTheory_V_PropA_torsFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA Formalism.GaloisCohomology
namespace UpperTheory.V.PropA
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (D : Type) [AddCommGroup D] [Module ℤ_[l] D] (g : Module.End ℤ_[l] D) (t : Module.End ℤ_[l] (D →ₗ[ℤ_[l]] QZ l)),
      Module.Finite ℤ_[l] (D →ₗ[ℤ_[l]] QZ l) → (∀ x φ, t x φ = x (g φ)) → (∀ φ : D, ∃ k : ℕ, ((g - 1) ^ k) φ = 0) → Unip t := by
  intro l _ D _ _ g t hfin ht hnil
  classical
  have hT := torsFin l D hfin
  choose k hk using hnil
  have key : ∀ (n : ℕ) (x : D →ₗ[ℤ_[l]] QZ l) (φ : D), ((t - 1) ^ n) x φ = x (((g - 1) ^ n) φ) := by
    intro n
    induction n with
    | zero =>
      intro x φ
      simp
    | succ n ih =>
      intro x φ
      rw [pow_succ, Module.End.mul_apply, ih]
      rw [pow_succ' (g - 1), Module.End.mul_apply]
      simp [ht, map_sub]
  refine ⟨hT.toFinset.sup k, fun x => ?_⟩
  obtain ⟨y, hy⟩ := dualDiv l D (((t - 1) ^ (hT.toFinset.sup k)) x) (by
    intro φ hφ
    rw [key]
    have hmem : φ ∈ hT.toFinset := by simpa using hφ
    have hle : k φ ≤ hT.toFinset.sup k := Finset.le_sup hmem
    rw [← Nat.sub_add_cancel hle, pow_add, Module.End.mul_apply, hk, map_zero, map_zero])
  exact ⟨y, by simpa using hy⟩
end UpperTheory.V.PropA
