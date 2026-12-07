-- Prove2me | Theorems.hex_1e.hex_73.Thm_GlobalTheory_ThetaScaledNe_normAtPlace_le_norm
-- name    : GlobalTheory.ThetaScaledNe.normAtPlace_le_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:51.373825+00:00
-- url     : https://prove2.me/theorems/1e73d018-3cbc-50e9-acbe-332e8a066dde
-- title:
--   Theta Scaled Ne: norm At Place le norm
-- statement:
--   The Theta Scaled Ne construction uses the norm At Place le norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumIndicatorNonzero.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSumIndicatorNonzero.lean#L12-L19

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenScaledInt
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSumIndicatorNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaScaledNe

theorem GlobalTheory.ThetaScaledNe.normAtPlace_le_norm {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (y : mixedEmbedding.mixedSpace F) : mixedEmbedding.normAtPlace w y ≤ ‖y‖ := by sorry
