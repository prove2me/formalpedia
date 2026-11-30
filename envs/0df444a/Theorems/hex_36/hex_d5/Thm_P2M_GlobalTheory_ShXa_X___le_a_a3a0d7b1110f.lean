-- Prove2me | Theorems.hex_36.hex_d5.Thm_P2M_GlobalTheory_ShXa_X___le_a_a3a0d7b1110f
-- name    : P2M_GlobalTheory_ShXa_X___le_a_a3a0d7b1110f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:48.696589+00:00
-- url     : https://prove2.me/theorems/36d5b6fe-3088-5309-847d-c0449da8286c
-- title:
--   P2 M Global Theory Sh Xa X   le a a3a0d7b1110f: P2 M Global Theory Sh Xa X   le a a3a0d7b1110f
-- statement:
--   The P2 M Global Theory Sh Xa X   le a a3a0d7b1110f construction uses the P2 M Global Theory Sh Xa X   le a a3a0d7b1110f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/XLeA.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/XLeA.lean#L10-L20

import Mathlib
import Definitions.hex_6a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ScaleFamilySizeRelationsEventually
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_47.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XLeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShXa

theorem P2M_GlobalTheory_ShXa_X___le_a_a3a0d7b1110f : ∀ {eps : ℝ} (Fm : FamP eps), ∃ x0 : ℝ, ∀ x ≥ x0, Fm.x1 < x → ∀ i : Fm.Ix x, (Fm.L x i).sc.X'' (Fm.D x i).R.n ≤ (Fm.L x i).sc.a := by sorry

alias «GlobalTheory».«ShXa».«X''_le_a» := P2M_GlobalTheory_ShXa_X___le_a_a3a0d7b1110f
