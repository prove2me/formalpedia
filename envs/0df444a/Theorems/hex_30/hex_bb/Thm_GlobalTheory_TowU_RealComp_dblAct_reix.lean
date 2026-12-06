-- Prove2me | Theorems.hex_30.hex_bb.Thm_GlobalTheory_TowU_RealComp_dblAct_reix
-- name    : GlobalTheory.TowU.RealComp.dblAct_reix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:10:06.645103+00:00
-- url     : https://prove2.me/theorems/30bb2994-befe-5f6c-ab71-3b617a9db894
-- title:
--   Real Comp: dbl Act reix
-- statement:
--   The Real Comp construction uses the dbl Act reix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxChangeRealisedCompAndReindex.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxChangeRealisedCompAndReindex.lean#L176-L180

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_72.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxChangeRealisedCompAndReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.RealComp
variable {F : Type} [Field F] [NumberField F] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem GlobalTheory.TowU.RealComp.dblAct_reix (e : κ' ≃ κ) :
    dblAct (fun w : (κ → AF F) × (κ → AF F) => (w.1 ∘ e, w.2 ∘ e)) =
      fun w => (w.1 ∘ Equiv.sumCongr e e, w.2 ∘ Equiv.sumCongr e e) := by sorry
