-- Prove2me | solution 2 for GlobalTheory.PieceCov.gramPl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:22:29.768062+00:00
-- url     : https://prove2.me/submissions/41dfee04-fecc-4869-a711-128ef4bae1e1

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]
theorem solution [StarRing E] {n j : ℕ} (X : InfinitePlace E → Matrix (Fin n) (Fin n) ℂ) (w : InfinitePlace E)
    (e : Fin j → Fin n → E) :
    Formalism.HN.gramPl (Pi.basisFun E (Fin n)) X w e = (cm w.embedding (X w) e)ᴴ * cm w.embedding (X w) e := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
