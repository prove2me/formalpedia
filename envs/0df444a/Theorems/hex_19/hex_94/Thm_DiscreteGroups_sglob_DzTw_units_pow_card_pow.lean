-- Prove2me | Theorems.hex_19.hex_94.Thm_DiscreteGroups_sglob_DzTw_units_pow_card_pow
-- name    : DiscreteGroups.sglob.DzTw.units_pow_card_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:36:02.236933+00:00
-- url     : https://prove2.me/theorems/19944448-27aa-56da-84ec-3a4cd1e0759c
-- title:
--   Dz Tw: units pow card pow
-- statement:
--   The Dz Tw construction uses the units pow card pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTwFin.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzTwFin.lean#L118-L119

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_81.hex_63.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTwFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.GLq GlobalTheory.SmGL CategoryTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzTw
variable {g : ℕ} [Fact g.Prime] {n : ℕ}

theorem DiscreteGroups.sglob.DzTw.units_pow_card_pow (u : (ZMod g)ˣ) (j : ℕ) : u ^ g ^ j = u := by sorry
