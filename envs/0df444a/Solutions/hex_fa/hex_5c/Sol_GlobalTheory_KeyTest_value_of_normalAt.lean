-- Prove2me | solution 1 for GlobalTheory.KeyTest.value_of_normalAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:25.694627+00:00
-- url     : https://prove2.me/submissions/28af6ac2-5a64-426f-9e1e-e0759e870daa

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_24.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRuleOneOfKeyFormula
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtScale
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEllipticKeyDataValueEqDiscriminant
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_33.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHomogeneousData
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInRuleEqDiscriminant
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_10.hex_75.Thm_GlobalTheory_KeyEq_normalAt_scale
import Theorems.hex_23.hex_7b.Thm_GlobalTheory_KeyHomogInhab_exists_homogeneous_data
import Theorems.hex_cb.hex_1f.Thm_GlobalTheory_KeyPow_normalAt_one_iff
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyTest
open GlobalTheory.KeyPow
namespace GlobalTheory.KeyTest
theorem _root_.solution (κ : KeyIn ℂ → ℂˣ)
    (hH : ∀ (P : Out.PolAV (Sp ℂ)) (hg rig hr th hth v hv th' hth' v' hv') (a : ℂ)
      (M : Matrix (Fin P.g) (Fin P.g) ℂ), (∀ i, LB.Sec.f th' i = constFn P.A.hom _ a * LB.Sec.f th i) →
      (∀ i, IsLieComb (M i) v (v' i)) →
      a ^ 8 * (κ ⟨P, hg, rig, hr, th', hth', v', hv'⟩ : ℂ) = M.det ^ 4 * κ ⟨P, hg, rig, hr, th, hth, v, hv⟩)
    (hN : ∀ (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) (τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ)
      (a b : Fin x.P.g → ℂ), (τ.IsSymm ∧ (τ.map Complex.im).PosDef ∧ (∀ i, a i = 0 ∨ a i = 1 / 2) ∧
        (∀ i, b i = 0 ∨ b i = 1 / 2) ∧
        (∀ z, z ∈ u.Λ ↔ ∃ m n : Fin x.P.g → ℤ, z = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) ∧
        u.IsRig x.rig ∧ u.IsFn x.th (thetaChar τ a b) ∧
        (∀ i, u.IsDiff (Pi.single i (2 * Real.pi * Complex.I)⁻¹) (x.v i))) → κ x = 1)
    (x : KeyIn ℂ) (τ M : Matrix (Fin x.P.g) (Fin x.P.g) ℂ) (a b : Fin x.P.g → ℂ) (c : ℂ)
    (hab : charHalf x.P.g a b) (hc : c ≠ 0) (hM : M.det ≠ 0) (hx : NormalAt x τ M a b c) :
    (κ x : ℂ) = M.det ^ 4 / c ^ 8 := by
  have hdet : M⁻¹.det = M.det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  obtain ⟨th', hth', v', hv', h₁, h₂⟩ :=
    GlobalTheory.KeyHomogInhab.exists_homogeneous_data ℂ x c⁻¹ M⁻¹ (inv_ne_zero hc) (by rw [hdet]; exact inv_ne_zero hM)
  obtain ⟨P, hg, rig, hr, th, hth, v, hv⟩ := x
  have h₃ := (GlobalTheory.KeyEq.normalAt_scale P hg rig hr th hth v hv th' hth' v' hv' c⁻¹ M⁻¹ h₁ h₂).2.2 τ M a b c hx
  rw [Matrix.nonsing_inv_mul M (Ne.isUnit hM), inv_mul_cancel₀ hc] at h₃
  obtain ⟨u, k₁, k₂, k₃, k₄, k₅, k₆⟩ :=
    (normalAt_one_iff ⟨P, hg, rig, hr, th', hth', v', hv'⟩ τ a b).1 h₃
  have h₄ := hN ⟨P, hg, rig, hr, th', hth', v', hv'⟩ u τ a b ⟨k₁, k₂, hab.1, hab.2, k₃, k₄, k₅, k₆⟩
  have h₅ := hH P hg rig hr th hth v hv th' hth' v' hv' c⁻¹ M⁻¹ h₁ h₂
  rw [h₄, hdet, Units.val_one] at h₅
  generalize (κ ⟨P, hg, rig, hr, th, hth, v, hv⟩ : ℂ) = k at h₅ ⊢
  generalize M.det = d at h₅ hM ⊢
  field_simp at h₅ ⊢
  linear_combination -h₅
end GlobalTheory.KeyTest
