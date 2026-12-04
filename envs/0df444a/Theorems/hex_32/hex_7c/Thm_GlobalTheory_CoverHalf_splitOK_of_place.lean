-- Prove2me | Theorems.hex_32.hex_7c.Thm_GlobalTheory_CoverHalf_splitOK_of_place
-- name    : GlobalTheory.CoverHalf.splitOK_of_place
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:09:12.964151+00:00
-- url     : https://prove2.me/theorems/327c2982-9982-5722-a302-55283ec1f3fe
-- title:
--   Cover Half: split OK of place
-- statement:
--   The Cover Half construction uses the split OK of place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L68-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHalfOfBasePins.lean#L68-L120

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.FWT Formalism.L2.Pj Formalism.L2.Pj.LPb ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open GlobalTheory GlobalTheory.CoverHalf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.CoverHalf.splitOK_of_place (PP : Pl D.host.E) {q : ℕ} (hq : q.Prime) (hc : Nat.card (kP PP) = q)
    (hu : (q : 𝓞 D.host.E) ∉ PP.asIdeal ^ 2) (h2 : (2 : 𝓞 D.host.E) ∉ PP.asIdeal) :
    (q : 𝓞 D.host.E) ∈ PP.asIdeal ∧ SplitOK D q := by sorry
