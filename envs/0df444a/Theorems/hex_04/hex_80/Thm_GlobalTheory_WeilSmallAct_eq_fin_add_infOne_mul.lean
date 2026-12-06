-- Prove2me | Theorems.hex_04.hex_80.Thm_GlobalTheory_WeilSmallAct_eq_fin_add_infOne_mul
-- name    : GlobalTheory.WeilSmallAct.eq_fin_add_infOne_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T22:56:47.92639+00:00
-- url     : https://prove2.me/theorems/0480a4d5-d33a-52d7-ba6a-036942fb69a6
-- title:
--   Weil Small Act: eq fin add inf One mul
-- statement:
--   The Weil Small Act construction uses the eq fin add inf One mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallUnitaryPreservesSchwartzSupport.lean#L29-L32

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_82.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallUnitaryPreservesSchwartzSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
noncomputable section
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.WeilSmallAct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.WeilSmallAct.eq_fin_add_infOne_mul (a : AF F) : a = finA F a.2 + infOne F * a := by sorry
