-- Prove2me | Theorems.hex_18.hex_2b.Thm_Formalism_GradedWeylDivisibility_dualWeylDominanceZ
-- name    : Formalism.GradedWeylDivisibility.dualWeylDominanceZ
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:52:34.837203+00:00
-- url     : https://prove2.me/theorems/182b4348-e642-4404-b87e-4e2fdc6e272c
-- title:
--   Graded Weyl Divisibility: dual Weyl Dominance Z
-- statement:
--   The Graded Weyl Divisibility construction uses the dual Weyl Dominance Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FinalC.lean#L100-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GradedWeylDivisibility/FinalC.lean#L100-L128

import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_c3.hex_4a.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_MinorExpLt
import Definitions.hex_5f.hex_c3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColLexInitMinor
import Definitions.hex_02.hex_75.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColumnLexBideterminant
import Definitions.hex_22.hex_00.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ColSums
import Definitions.hex_f3.hex_3f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SSYTPeel
import Definitions.hex_f2.hex_0f.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SSYTExists
import Definitions.hex_58.hex_17.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_CompDeg
import Definitions.hex_61.hex_92.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LeadComp
import Definitions.hex_e6.hex_6c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelDecomp
import Definitions.hex_92.hex_76.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelHomog
import Definitions.hex_cf.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelLead
import Definitions.hex_cf.hex_d3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_EvalDeg
import Definitions.hex_d9.hex_5b.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_PeelDegBound
import Definitions.hex_8d.hex_a2.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_TwoColumn
import Definitions.hex_5d.hex_e8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LeadInterlaced
import Definitions.hex_0d.hex_42.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_SMSAssembly
import Definitions.hex_0a.hex_6e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_StandardMonomialSpanOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GradedWeylDivisibility

theorem Formalism.GradedWeylDivisibility.dualWeylDominanceZ :
    ∀ (r n : ℕ) (ν : Fin n → ℕ), n ≤ r → Antitone ν → ∀ f ∈ dualWeyl ℤ r n ν, ∀ m ∈ f.support,
      (∀ k : ℕ, (∑ a : Fin r with a.val < k, rowDeg m a) ≤ ∑ a : Fin r with a.val < k, rowNu (r := r) ν a) ∧
      ∑ a : Fin r, rowDeg m a = ∑ a : Fin r, rowNu (r := r) ν a := by sorry
