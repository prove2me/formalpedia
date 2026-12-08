-- Prove2me | solution 3 for GlobalTheory.LipschitzCovol.embPlace_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:05.069555+00:00
-- url     : https://prove2.me/submissions/65f06ec0-adc9-473e-b9d0-fdcc4bb7a10c

import Definitions.hex_05.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RembApply
import Definitions.hex_07.hex_46.Def_Formalism_LatticeTheta_Statement
import Definitions.hex_4f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeFractionalIdealRealLatticeImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField nonZeroDivisors MeasureTheory GlobalTheory.LipschitzTR GlobalTheory.IndefiniteRowSideFullHecke.TraceDualDifferent
open scoped FourierTransform RealInnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.LipschitzCovol
open NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem solution (w : {w : InfinitePlace F // IsReal w}) :
    (embPlace.symm w : F →+* ℝ) = embedding_of_isReal w.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold embedding_of_isReal; first | rfl | simp_all | ring | omega | grind | aesop)
