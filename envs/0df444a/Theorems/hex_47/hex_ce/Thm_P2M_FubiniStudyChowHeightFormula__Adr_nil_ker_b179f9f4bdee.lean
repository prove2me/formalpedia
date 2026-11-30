-- Prove2me | Theorems.hex_47.hex_ce.Thm_P2M_FubiniStudyChowHeightFormula__Adr_nil_ker_b179f9f4bdee
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_nil_ker_b179f9f4bdee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:09.656088+00:00
-- url     : https://prove2.me/theorems/47ce7685-55c4-588d-a4eb-eae2eadfb5aa
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr nil ker b179f9f4bdee: P2 M Fubini Study Chow Height Formula  Adr nil ker b179f9f4bdee
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr nil ker b179f9f4bdee construction uses the P2 M Fubini Study Chow Height Formula  Adr nil ker b179f9f4bdee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L137-L140

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_nil_ker_b179f9f4bdee {γ : DividedPowers I} (T : Thick γ s) : IsNilpotent (RingHom.ker T.π) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«nil_ker» := P2M_FubiniStudyChowHeightFormula__Adr_nil_ker_b179f9f4bdee
