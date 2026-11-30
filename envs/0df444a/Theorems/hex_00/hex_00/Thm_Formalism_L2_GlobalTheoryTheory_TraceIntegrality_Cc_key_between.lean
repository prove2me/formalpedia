-- Prove2me | Theorems.hex_00.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_key_between
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.key_between
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:18:10.547182+00:00
-- url     : https://prove2.me/theorems/0000c9a0-dd0b-5921-b5af-7769eb438d6e
-- title:
--   Cc: key between
-- statement:
--   The Cc construction uses the key between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L143-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordH.lean#L143-L174

import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped ComplexOrder
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E] [StarRing E]
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.key_between (S : HSpace E) (q : ℕ) (L : Submodule (𝓞 E) S.V) (b : Module.Basis (Fin S.rank) E S.V)
    (hL : Submodule.IsLattice E L) (hq : LatT S q L) (hbL : ∀ c, b c ∈ L) :
    (keyOf S b L).2 ∈ Between (keyOf S b L).1 := by sorry
