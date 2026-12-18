-- Prove2me | Theorems.hex_1d.hex_fa.Thm_GlobalTheory_ThK_BotFixFin_fstA_eInf
-- name    : GlobalTheory.ThK.BotFixFin.fstA_eInf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:21:30.760006+00:00
-- url     : https://prove2.me/theorems/1dfa6d98-25e7-5d4c-bd7e-e05fce6fe175
-- title:
--   Bot Fix Fin: fst A e Inf
-- statement:
--   The Bot Fix Fin construction uses the fst A e Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftSchwartzCompactInvariant.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftSchwartzCompactInvariant.lean#L28-L29

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_32.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupFixingSchwartz
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_4d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftSchwartzCompactInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.ThK.ConeEuler
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.BotFixFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.BotFixFin.fstA_eInf : fstA F (eInf F) = 1 := by sorry
