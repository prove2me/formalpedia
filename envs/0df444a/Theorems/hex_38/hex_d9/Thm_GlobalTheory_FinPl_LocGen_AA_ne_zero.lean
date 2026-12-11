-- Prove2me | Theorems.hex_38.hex_d9.Thm_GlobalTheory_FinPl_LocGen_AA_ne_zero
-- name    : GlobalTheory.FinPl.LocGen.AA_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:06:38.078771+00:00
-- url     : https://prove2.me/theorems/38d9f3de-4429-517b-ba11-cd9aeb29ff81
-- title:
--   Loc Gen: AA ne zero
-- statement:
--   The Loc Gen construction uses the AA ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPeriodIdealLocalGeneratorAtSplitPoint.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsPeriodIdealLocalGeneratorAtSplitPoint.lean#L21-L28

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_6e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSelfDualLatticeSplitPlaceDecomposition
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_5b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulIdemSumEqZeroOfNotMem
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPeriodIdealLocalGeneratorAtSplitPoint
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_31.hex_81.Thm_GlobalTheory_LatVacFull_AA_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LocGen

theorem GlobalTheory.FinPl.LocGen.AA_ne_zero (D : D7) : D.host.AA ≠ 0 := by sorry
