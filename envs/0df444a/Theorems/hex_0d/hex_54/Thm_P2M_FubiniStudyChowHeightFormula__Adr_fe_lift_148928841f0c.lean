-- Prove2me | Theorems.hex_0d.hex_54.Thm_P2M_FubiniStudyChowHeightFormula__Adr_fe_lift_148928841f0c
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_fe_lift_148928841f0c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:11.420695+00:00
-- url     : https://prove2.me/theorems/0d54ca71-0806-5fbc-b72d-bc235adbd416
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr fe lift 148928841f0c: P2 M Fubini Study Chow Height Formula  Adr fe lift 148928841f0c
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr fe lift 148928841f0c construction uses the P2 M Fubini Study Chow Height Formula  Adr fe lift 148928841f0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/IsNilpotentOfIsNilDP.lean#L17-L31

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_fe_lift_148928841f0c (t : P →+* A) (ht : t.FormallyEtale) (π : B →+* C) (hπ : Function.Surjective π)
    (hn : IsNilpotent (RingHom.ker π)) (u : P →+* B) (f : A →+* C) (h : f.comp t = π.comp u) :
    ∃ g : A →+* B, g.comp t = u ∧ π.comp g = f := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«fe_lift» := P2M_FubiniStudyChowHeightFormula__Adr_fe_lift_148928841f0c
