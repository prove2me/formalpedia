-- Prove2me | Theorems.hex_19.hex_82.Thm_P2M_GlobalTheory_LeviHC_UnipFrame_incM_mul__b3f9e4b944e8
-- name    : P2M_GlobalTheory_LeviHC_UnipFrame_incM_mul__b3f9e4b944e8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:24.608142+00:00
-- url     : https://prove2.me/theorems/1982d236-645b-580b-a0ce-ea09d3ec30a5
-- title:
--   P2 M Global Theory Levi HC Unip Frame inc M mul  b3f9e4b944e8: P2 M Global Theory Levi HC Unip Frame inc M mul  b3f9e4b944e8
-- statement:
--   The P2 M Global Theory Levi HC Unip Frame inc M mul  b3f9e4b944e8 construction uses the P2 M Global Theory Levi HC Unip Frame inc M mul  b3f9e4b944e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBlockTriangularNilpotent.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBlockTriangularNilpotent.lean#L14-L17

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_3d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBlockTriangularNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.UnipFrame
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviHC_UnipFrame_incM_mul__b3f9e4b944e8 {l m k : ℕ} (A : Matrix (Fin l) (Fin m) E) (B : Matrix (Fin m) (Fin k) E) :
    incM F (A * B) = incM F A * incM F B := by sorry

alias «GlobalTheory».«LeviHC».«UnipFrame».«incM_mul'» := P2M_GlobalTheory_LeviHC_UnipFrame_incM_mul__b3f9e4b944e8
