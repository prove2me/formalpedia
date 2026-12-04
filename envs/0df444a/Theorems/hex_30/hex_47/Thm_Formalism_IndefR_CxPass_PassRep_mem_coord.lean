-- Prove2me | Theorems.hex_30.hex_47.Thm_Formalism_IndefR_CxPass_PassRep_mem_coord
-- name    : Formalism.IndefR.CxPass.PassRep.mem_coord
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:07:37.415715+00:00
-- url     : https://prove2.me/theorems/30475900-45f8-5b37-9f0c-6969625f91ad
-- title:
--   Pass Rep: mem coord
-- statement:
--   The Pass Rep construction uses the mem coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L40-L47

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_31.hex_eb.Thm_Formalism_L2_DIV_BlockDat_mem_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)

theorem Formalism.IndefR.CxPass.PassRep.mem_coord (Z : Submodule K B.S.Forms) (w : Fin B.S.dim → K) :
    w ∈ B.coord Z ↔ B.S.basis.equivFun.symm w ∈ Z := by sorry
