-- Prove2me | solution 1 for GlobalTheory.FrameSection.secDiag_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:47:58.857764+00:00
-- url     : https://prove2.me/submissions/36a0e2b7-3cc0-4edf-b56d-0cdf877ecc82

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_da.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
open GlobalTheory GlobalTheory.FrameSection
variable {k r : ℕ}
namespace GlobalTheory.FrameSection
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hT : 0 < Tz k r z) (hT' : 0 < Tz k r z')
    (π : Equiv.Perm (Fin (r + 1))) {d0 : Fin (r + 1) → ℂ} (hd0 : ∀ a, d0 a ≠ 0) (b : Fin (r + 1)) :
    secDiag k r z z' π d0 b ≠ 0 := by
  have hμ : 0 < Real.sqrt (Tz k r z' / Tz k r z) := Real.sqrt_pos.2 (div_pos hT' hT)
  have hμ' : ((Real.sqrt (Tz k r z' / Tz k r z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  unfold secDiag
  split_ifs
  · exact mul_ne_zero hμ' (hd0 b)
  · exact hd0 b
end GlobalTheory.FrameSection
