-- Prove2me | Theorems.hex_27.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__one_ffaa2a3af339
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Afc_map__one_ffaa2a3af339
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:10.965945+00:00
-- url     : https://prove2.me/theorems/27f5836e-972e-513e-88ad-57811c58c57d
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Afc map  one ffaa2a3af339: P2 M Positivity Theory Siegel Weil Formula Afc map  one ffaa2a3af339
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Afc map  one ffaa2a3af339 construction uses the P2 M Positivity Theory Siegel Weil Formula Afc map  one ffaa2a3af339 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L142-L143

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem P2M_PositivityTheory_SiegelWeilFormula_Afc_map__one_ffaa2a3af339 {p : Type} [DecidableEq p] : (1 : Matrix p p E).map σ = 1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Afc».«mapσ_one» := P2M_PositivityTheory_SiegelWeilFormula_Afc_map__one_ffaa2a3af339
