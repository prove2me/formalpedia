-- Prove2me | Theorems.hex_2e.hex_f4.Thm_P2M_GlobalTheory_SplitUpStd_sec_mul__cdeef830da50
-- name    : P2M_GlobalTheory_SplitUpStd_sec_mul__cdeef830da50
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:06.125291+00:00
-- url     : https://prove2.me/theorems/2ef48356-1e44-56cb-a2bb-dfc422701b40
-- title:
--   P2 M Global Theory Split Up Std sec mul  cdeef830da50: P2 M Global Theory Split Up Std sec mul  cdeef830da50
-- statement:
--   The P2 M Global Theory Split Up Std sec mul  cdeef830da50 construction uses the P2 M Global Theory Split Up Std sec mul  cdeef830da50 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralMatrixSplitPlaceMemStdHomLattice.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegralMatrixSplitPlaceMemStdHomLattice.lean#L19-L23

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSelfDualLatticeSplitPlaceDecomposition
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_5b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulIdemSumEqZeroOfNotMem
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
import Definitions.hex_f7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHomCompletionStableSplitIdempoten
import Definitions.hex_3a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralMatrixSplitPlaceMemStdHomLattice
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SplitUpStd
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_SplitUpStd_sec_mul__cdeef830da50 (q : GlobalTheory.FinPl.SplitPt D k) (a : k) (b : AE D) : q.sec a * b = q.sec (a * q.pr b) := by sorry

alias «GlobalTheory».«SplitUpStd».«sec_mul'» := P2M_GlobalTheory_SplitUpStd_sec_mul__cdeef830da50
