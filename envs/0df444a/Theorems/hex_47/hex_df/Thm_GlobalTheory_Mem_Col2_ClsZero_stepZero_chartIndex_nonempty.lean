-- Prove2me | Theorems.hex_47.hex_df.Thm_GlobalTheory_Mem_Col2_ClsZero_stepZero_chartIndex_nonempty
-- name    : GlobalTheory.Mem.Col2.ClsZero.stepZero_chartIndex_nonempty
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:12:39.795352+00:00
-- url     : https://prove2.me/theorems/47dfcf0b-d14e-5519-aa10-b6caf88d356e
-- title:
--   Cls Zero: step Zero chart Index nonempty
-- statement:
--   The Cls Zero construction uses the step Zero chart Index nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepZeroClassesBijectiveSameDeco.lean#L123-L125

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ClsZero
attribute [local instance] starE
variable {B : Base} {X : PreX B.toPre} {I : TC B X}

theorem GlobalTheory.Mem.Col2.ClsZero.stepZero_chartIndex_nonempty (h : I.Ok) (a : I.ι) : Nonempty (Idx I.sel (I.tup a) (I.idx a) 0) := by sorry
