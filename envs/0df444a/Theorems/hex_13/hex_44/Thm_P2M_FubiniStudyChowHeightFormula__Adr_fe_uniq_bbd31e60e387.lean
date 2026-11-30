-- Prove2me | Theorems.hex_13.hex_44.Thm_P2M_FubiniStudyChowHeightFormula__Adr_fe_uniq_bbd31e60e387
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_fe_uniq_bbd31e60e387
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:13.520585+00:00
-- url     : https://prove2.me/theorems/1344ddae-3259-5da3-8386-86ea5fd89bcf
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr fe uniq bbd31e60e387: P2 M Fubini Study Chow Height Formula  Adr fe uniq bbd31e60e387
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr fe uniq bbd31e60e387 construction uses the P2 M Fubini Study Chow Height Formula  Adr fe uniq bbd31e60e387 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L33-L42

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
variable {P A B C : Type} [CommRing P] [CommRing A] [CommRing B] [CommRing C]

theorem P2M_FubiniStudyChowHeightFormula__Adr_fe_uniq_bbd31e60e387 (t : P →+* A) (ht : t.FormallyEtale) (π : B →+* C) (hn : IsNilpotent (RingHom.ker π))
    (g₁ g₂ : A →+* B) (h : g₁.comp t = g₂.comp t) (h' : π.comp g₁ = π.comp g₂) : g₁ = g₂ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«fe_uniq» := P2M_FubiniStudyChowHeightFormula__Adr_fe_uniq_bbd31e60e387
