-- Prove2me | Theorems.hex_08.hex_65.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT_one_sub_bl__984d1516e152
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LPartFT_one_sub_bl__984d1516e152
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:02:41.854925+00:00
-- url     : https://prove2.me/theorems/08659beb-b31c-57e4-8dc1-88e942454686
-- title:
--   P2 M Positivity Theory Rg Rsw L LPart FT one sub bl  984d1516e152: P2 M Positivity Theory Rg Rsw L LPart FT one sub bl  984d1516e152
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LPart FT one sub bl  984d1516e152 construction uses the P2 M Positivity Theory Rg Rsw L LPart FT one sub bl  984d1516e152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTE.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTE.lean#L25-L27

import Definitions.hex_be.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTD
import Definitions.hex_0b.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar GlobalTheory.CompanionTheory.ThetaPoisson
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPartFT
variable {D : D7} {n r t : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LPartFT_one_sub_bl__984d1516e152 {R : Type} [CommRing R] (hn : r + t = n) :
    1 - bl hn (1 : Matrix (Fin r) (Fin r) R) 0 0 0 = bl hn 0 0 0 1 := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LPartFT».«one_sub_bl'» := P2M_PositivityTheory_Rg_Rsw_L_LPartFT_one_sub_bl__984d1516e152
