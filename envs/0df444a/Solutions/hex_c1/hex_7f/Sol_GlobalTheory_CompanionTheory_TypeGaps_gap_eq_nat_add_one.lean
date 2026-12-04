-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TypeGaps.gap_eq_nat_add_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:46:52.039407+00:00
-- url     : https://prove2.me/submissions/cb971c57-89d7-4497-be1b-0b931ba89ef1

import Mathlib
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_da.hex_db.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsDifferByIntegersStatement
import Definitions.hex_33.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_TypeExponentsConsecutiveGap
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b0.hex_a4.Thm_GlobalTheory_T_type_exponents_differ_by_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TypeGaps
namespace GlobalTheory.CompanionTheory.TypeGaps
theorem _root_.solution :
    ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
      (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)) (π : B.Mat k r → (Wq →L[ℂ] Wq)) (u : ℕ → ℝ),
      inWb k r z → 0 < Tz k r z → IsType k r z π u →
      (∀ i ∈ Finset.Ico 1 k, u (i + 1) + 1 ≤ u i) →
      ∀ i ∈ Finset.Icc 1 (k - 1), ∃ N : ℕ, u i - u (i + 1) = (N : ℝ) + 1 := by
  intro Wq _ _ _ k r z π u hz hT hty hdec i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨N, hN⟩ := GlobalTheory.T.type_exponents_differ_by_integers Wq k r z π u hz hT hty i
    (Finset.mem_Icc.2 ⟨hi.1, by omega⟩) (i + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have h1 := hdec i (Finset.mem_Ico.2 ⟨hi.1, by omega⟩)
  have h2 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have h3 : (1 : ℤ) ≤ N := by exact_mod_cast h2
  refine ⟨(N - 1).toNat, ?_⟩
  have h4 : (((N - 1).toNat : ℕ) : ℤ) = N - 1 := Int.toNat_of_nonneg (by omega)
  have h5 : (((N - 1).toNat : ℕ) : ℝ) = (N : ℝ) - 1 := by exact_mod_cast h4
  rw [hN, h5]
  ring
end GlobalTheory.CompanionTheory.TypeGaps
