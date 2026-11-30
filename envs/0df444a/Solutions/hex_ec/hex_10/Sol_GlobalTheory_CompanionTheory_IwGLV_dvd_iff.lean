-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwGLV.dvd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:51:20.280276+00:00
-- url     : https://prove2.me/submissions/6ef6b940-74ae-4fba-8425-5eaec6a9cd2d

import Mathlib
import Definitions.hex_17.hex_ea.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_CasselmanStrictlyDominantExample
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdInvOfBlockTriangular
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Theorems.hex_2e.hex_ef.Thm_GlobalTheory_CompanionTheory_IwGLV_v_pi_ne
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CompanionTheory_IwGLV_le_pi_of_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.IwahoriFactor
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwGLV
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L}
  (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
include hϖ
namespace GlobalTheory.CompanionTheory.IwGLV
theorem _root_.solution (x : OL L) : piO hϖ ∣ x ↔ Valued.v (x : L) < 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    show Valued.v (ϖ * (c : L)) < 1
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' (v_pi_lt hϖ) c.2
  · intro h
    have hv0 := v_pi_ne hϖ
    have h0 : ϖ ≠ 0 := fun e => hv0 (by rw [e, map_zero])
    refine ⟨⟨ϖ⁻¹ * x, ?_⟩, Subtype.ext ?_⟩
    · show Valued.v (ϖ⁻¹ * (x : L)) ≤ 1
      rw [map_mul, map_inv₀]
      exact (inv_mul_le_one₀ (zero_lt_iff.2 hv0)).2 (le_pi_of_lt_one hϖ h)
    · show (x : L) = ϖ * (ϖ⁻¹ * x)
      field_simp
end GlobalTheory.CompanionTheory.IwGLV
