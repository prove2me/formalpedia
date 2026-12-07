-- Prove2me | Theorems.hex_34.hex_ce.Thm_GlobalTheory_FinComm_Surj_mul_adAt_eq_zero
-- name    : GlobalTheory.FinComm.Surj.mul_adAt_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:34:41.142677+00:00
-- url     : https://prove2.me/theorems/34ce311e-2866-577d-ac51-2293903182fa
-- title:
--   Surj: mul ad At eq zero
-- statement:
--   The Surj construction uses the mul ad At eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalPointModelEval.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalPointModelEval.lean#L20-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_49.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.FinComm GlobalTheory.FinComm.Surj
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.FinComm.Surj.mul_adAt_eq_zero (v : Pl F) (a : Fv F v) {u : AF F} (hu : evFin F v u = 0) : u * adAt v a = 0 := by sorry
