-- Prove2me | Theorems.hex_18.hex_78.Thm_P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_ff_inl_3bfcf60da88c
-- name    : P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_ff_inl_3bfcf60da88c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:38:04.191661+00:00
-- url     : https://prove2.me/theorems/1878d08d-7bef-544c-acd0-4f95c828d6e9
-- title:
--   P2 M Positivity Theory Rg Rsw L LPart FT  e ff inl 3bfcf60da88c: P2 M Positivity Theory Rg Rsw L LPart FT  e ff inl 3bfcf60da88c
-- statement:
--   The P2 M Positivity Theory Rg Rsw L LPart FT  e ff inl 3bfcf60da88c construction uses the P2 M Positivity Theory Rg Rsw L LPart FT  e ff inl 3bfcf60da88c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTB.lean#L110-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/ThetaIdempotents/ThetaCoefficients/LPartFTB.lean#L110-L111

import Definitions.hex_76.hex_da.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTA
import Definitions.hex_19.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_LPartFTB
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
open PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisCovar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LPartFT
variable {n r t : ℕ}

theorem P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_ff_inl_3bfcf60da88c (hn : r + t = n) (k : Fin t) : πe hn (ff hn (Sum.inl k)) = ee hn (Sum.inr k) := by sorry

alias «PositivityTheory».«Rg».«Rsw».«L».«LPartFT».«πe_ff_inl» := P2M_PositivityTheory_Rg_Rsw_L_LPartFT__e_ff_inl_3bfcf60da88c
