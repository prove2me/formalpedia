-- Prove2me | solution 1 for GlobalTheory.LineZeroForm.snd_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:13:49.623749+00:00
-- url     : https://prove2.me/submissions/71849b68-c856-40c3-bafb-5ef47c5d0efe

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSumSplitTensor
import Definitions.hex_bc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonrealCharFunctionalUnique
import Theorems.hex_7c.hex_2e.Thm_GlobalTheory_LineZeroForm_submatrix_mul_diagR
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LineZeroForm
open Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a b : ℕ}
namespace GlobalTheory.LineZeroForm
theorem _root_.solution (Y : Matrix (Fin a) (Fin (a + b)) k) (g : GL (Fin a) k) :
    snd (Y * diagR g) = snd Y := by
  rw [snd, submatrix_mul_diagR, toCols₂_fromCols, snd]
end GlobalTheory.LineZeroForm
