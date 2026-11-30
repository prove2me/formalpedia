-- Prove2me | Theorems.hex_1a.hex_32.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_898c551a6d79
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_898c551a6d79
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:43:18.821132+00:00
-- url     : https://prove2.me/theorems/1a32adbc-8fd5-540a-836c-98ebb71e92df
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists lift 898c551a6d79: P2 M Fubini Study Chow Height Formula  Adr exists lift 898c551a6d79
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists lift 898c551a6d79 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists lift 898c551a6d79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L292-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L292-L296

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_c4.hex_26.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_exists_lift_90a0816ea782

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_898c551a6d79 (U : Chart s) (T : Thick (dp0 R) s) (h : ⊤ ≤ T.x ⁻¹ᵁ U.1.1) : Nonempty (bas s U.1 ⟶ T) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_lift» := P2M_FubiniStudyChowHeightFormula__Adr_exists_lift_898c551a6d79
