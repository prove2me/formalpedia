-- Prove2me | Theorems.hex_0a.hex_10.Thm_PositivityTheory_Rg_BcB_F_Choice_IndefiniteRowSideFullHecke_sum_split
-- name    : PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.sum_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:18:40.62177+00:00
-- url     : https://prove2.me/theorems/0a101a67-77a8-5529-83d6-ec190ddf548e
-- title:
--   Indefinite Row Side Full Hecke: sum split
-- statement:
--   The Indefinite Row Side Full Hecke construction uses the sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/SumPairSignEqRho.lean#L77-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/ShuffleChoices/SumPairSignEqRho.lean#L77-L94

import Definitions.hex_d2.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_ShufStd
import Definitions.hex_36.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_UnitPowerEqResiduePower
import Definitions.hex_76.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ShuffleChoices_SumPairSignEqRho
import Theorems.hex_76.hex_7d.Thm_Formalism_FourierDecayAlt_P_B2x5_sum_split
import Theorems.hex_46.hex_db.Thm_Formalism_MainNotions_BridgeLemma_sum_split
import Theorems.hex_7d.hex_5a.Thm_Formalism_SL_P_SphereChartDerivatives_sum_split
import Theorems.hex_c4.hex_34.Thm_GlobalTheory_CapelliTop_sum_split
import Theorems.hex_b9.hex_45.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_sum_split
import Theorems.hex_ca.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_Base0_sum_split
import Theorems.hex_13.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_sum_split
import Theorems.hex_f0.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_sum_split
import Theorems.hex_ce.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthonormalChartBounds_sum_split
import Theorems.hex_85.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_FD_PositiveSpanMatrices_sum_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
  PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Choice PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke

theorem PositivityTheory.Rg.BcB.F.Choice.IndefiniteRowSideFullHecke.sum_split {n : ℕ} (f : Fin n → ℤ) :
    ∑ k, f k = ∑ i, (f (lo n i) + f (hi n i)) + ∑ t, f (md n t) := by sorry
