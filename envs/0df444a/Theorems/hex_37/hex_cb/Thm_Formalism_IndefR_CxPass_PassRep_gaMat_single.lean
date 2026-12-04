-- Prove2me | Theorems.hex_37.hex_cb.Thm_Formalism_IndefR_CxPass_PassRep_gaMat_single
-- name    : Formalism.IndefR.CxPass.PassRep.gaMat_single
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:07:26.434236+00:00
-- url     : https://prove2.me/theorems/37cb1e69-0d7a-5cc0-bdc2-abea20315a9f
-- title:
--   Pass Rep: ga Mat single
-- statement:
--   The Pass Rep construction uses the ga Mat single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L111-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassRep.lean#L111-L113

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_56.hex_82.Thm_Formalism_L2_DIV_BlockDat_gaMat_single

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

theorem Formalism.IndefR.CxPass.PassRep.gaMat_single (g : G) : B.S.gaMat B.r (MonoidAlgebra.single g 1) = B.S.actMat B.r g := by sorry
