-- Prove2me | Theorems.hex_00.hex_0c.Thm_GlobalTheory_ThK_ctBigCone
-- name    : GlobalTheory.ThK.ctBigCone
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T23:18:02.317251+00:00
-- url     : https://prove2.me/theorems/000c5002-a3fb-5187-9479-87ff9ef11ba4
-- title:
--   Th K: ct Big Cone
-- statement:
--   The Th K construction uses the ct Big Cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigConstantTermCone.lean#L16-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BigConstantTermCone.lean#L16-L60

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralStabilizerStatement
import Definitions.hex_24.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAEigenIntegralHaarStatement
import Definitions.hex_9a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomainStatement
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCharacterModulusStatement
import Definitions.hex_fb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigConstantTermCone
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK

theorem GlobalTheory.ThK.ctBigCone (hKP : GlobalTheory.ThK.KP) : GlobalTheory.ThK.CTBigCone := by sorry
