-- Prove2me | Theorems.hex_14.hex_6f.Thm_GlobalTheory_Mem_Col2_ChEx_q_disj
-- name    : GlobalTheory.Mem.Col2.ChEx.q_disj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T21:09:00.412648+00:00
-- url     : https://prove2.me/theorems/146f26d9-3d2b-539e-8694-915bdce0b146
-- title:
--   Ch Ex: q disj
-- statement:
--   The Ch Ex construction uses the q disj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemCutQGrp.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemCutQGrp.lean#L109-L111

import Mathlib
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChart
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_b2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevQFiniteIndexAndRoot
import Definitions.hex_16.hex_9e.Def_Formalism_LocalToGlobal_Columns_TwQBOpen
import Definitions.hex_7e.hex_f0.Def_Formalism_LocalToGlobal_Columns_TwQExact
import Definitions.hex_7d.hex_e0.Def_Formalism_LocalToGlobal_Columns_TwQLat
import Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChEx
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)

theorem GlobalTheory.Mem.Col2.ChEx.q_disj (hI : I.Ok) (a : I.ι) : ∀ P ∈ QE I.sel (I.tup a : Chr B.fields.F B.fields.E B.fields.K), P ∉ (B.primes X).vGs := by sorry
