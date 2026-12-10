-- Prove2me | Theorems.hex_29.hex_db.Thm_GlobalTheory_EisRes_eisCore_of_kazhdanPatterson
-- name    : GlobalTheory.EisRes.eisCore_of_kazhdanPatterson
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:21:06.30218+00:00
-- url     : https://prove2.me/theorems/29db6455-8198-5999-bc4e-a16c6f26f632
-- title:
--   Eis Res: eis Core of kazhdan Patterson
-- statement:
--   The Eis Res construction uses the eis Core of kazhdan Patterson property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinAtMinusRho.lean#L17-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinAtMinusRho.lean#L17-L93

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_4a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingStatement
import Definitions.hex_22.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyUniformModerateGrowth
import Definitions.hex_aa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRhoOfCore
import Definitions.hex_d1.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinConstantTermSettingAltBis
import Definitions.hex_55.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRho
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)

theorem GlobalTheory.EisRes.eisCore_of_kazhdanPatterson (hK : GlobalTheory.ThK.KP) : EisCore := by sorry
