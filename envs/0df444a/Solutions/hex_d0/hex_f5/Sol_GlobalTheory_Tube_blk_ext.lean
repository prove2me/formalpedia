-- Prove2me | solution 1 for GlobalTheory.Tube.blk_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:19:34.699875+00:00
-- url     : https://prove2.me/submissions/2dbfc0f7-54ba-4dcf-a47e-7b8daf93e58f

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetImageBall
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_b4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MatrixExtLast
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_MatrixExtLast_matrix_ext_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.Tube
namespace GlobalTheory.Tube
theorem _root_.solution {k : ℕ} {M N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (h1 : ∀ i j : Fin k, M i.castSucc j.castSucc = N i.castSucc j.castSucc)
    (h2 : ∀ i : Fin k, M i.castSucc (Fin.last k) = N i.castSucc (Fin.last k))
    (h3 : ∀ j : Fin k, M (Fin.last k) j.castSucc = N (Fin.last k) j.castSucc)
    (h4 : M (Fin.last k) (Fin.last k) = N (Fin.last k) (Fin.last k)) : M = N := by
  first
  | exact @_root_.GlobalTheory.MatrixExtLast.matrix_ext_last
  | exact _root_.GlobalTheory.MatrixExtLast.matrix_ext_last
  | (apply _root_.GlobalTheory.MatrixExtLast.matrix_ext_last <;> assumption)
  | (intros; apply _root_.GlobalTheory.MatrixExtLast.matrix_ext_last <;> assumption)
  | (intros; apply @_root_.GlobalTheory.MatrixExtLast.matrix_ext_last <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.MatrixExtLast.matrix_ext_last ..)
end GlobalTheory.Tube
