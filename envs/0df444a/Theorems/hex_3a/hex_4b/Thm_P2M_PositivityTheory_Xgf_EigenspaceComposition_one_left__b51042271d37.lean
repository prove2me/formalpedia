-- Prove2me | Theorems.hex_3a.hex_4b.Thm_P2M_PositivityTheory_Xgf_EigenspaceComposition_one_left__b51042271d37
-- name    : P2M_PositivityTheory_Xgf_EigenspaceComposition_one_left__b51042271d37
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:12:19.936283+00:00
-- url     : https://prove2.me/theorems/3a4bf27d-eb7d-5d9e-8497-46eee971ae69
-- title:
--   P2 M Positivity Theory Xgf Eigenspace Composition one left  b51042271d37: P2 M Positivity Theory Xgf Eigenspace Composition one left  b51042271d37
-- statement:
--   The P2 M Positivity Theory Xgf Eigenspace Composition one left  b51042271d37 construction uses the P2 M Positivity Theory Xgf Eigenspace Composition one left  b51042271d37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GFrameBC.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GFrameBC.lean#L33-L36

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_07.hex_7b.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GBridge
import Definitions.hex_f3.hex_74.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GModel
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_FrameBCLin
import Definitions.hex_3c.hex_81.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GFrameBC
import Theorems.hex_6d.hex_55.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_one_left__f4b8b6e904c4
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.EigenspaceComposition

theorem P2M_PositivityTheory_Xgf_EigenspaceComposition_one_left__b51042271d37 {S : Scheme.{0}} (G : Over S) [GrpObj G] (Y : Over S) :
    (1 : Y ⟶ G).left = Y.hom ≫ (η[G] : 𝟙_ (Over S) ⟶ G).left := by sorry

alias «PositivityTheory».«Xgf».«EigenspaceComposition».«one_left'» := P2M_PositivityTheory_Xgf_EigenspaceComposition_one_left__b51042271d37
