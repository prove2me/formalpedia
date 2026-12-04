-- Prove2me | Theorems.hex_07.hex_6f.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_subAll_comp
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.subAll_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:14:47.10024+00:00
-- url     : https://prove2.me/theorems/076f71f4-5712-5c66-ba6b-b0f65a66a3cf
-- title:
--   Col Val S: sub All comp
-- statement:
--   The Col Val S construction uses the sub All comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/MemIffOfLocBasisG.lean#L11-L23

import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Definitions.hex_03.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_MemIffOfLocBasisG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.ColValS.subAll_comp {K : Type} [Field K] {ι : Type} {n : ℕ} (g h : ι → Matrix (Fin n) (Fin n) K)
    (p : MvPolynomial (ι × Fin n × Fin n) K) :
    subAll g (subAll h p) = subAll (fun τ => g τ * h τ) p := by sorry
