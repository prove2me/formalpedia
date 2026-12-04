-- Prove2me | Theorems.hex_3c.hex_2d.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul_7990a369e275
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul_7990a369e275
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:11.693783+00:00
-- url     : https://prove2.me/theorems/3c2d4ff6-6d66-58be-a657-c7017b01f93e
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Afc map  mul 7990a369e275: P2 M Positivity Theory Siegel Weil Formula Afc map  mul 7990a369e275
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Afc map  mul 7990a369e275 construction uses the P2 M Positivity Theory Siegel Weil Formula Afc map  mul 7990a369e275 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L136-L137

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

theorem P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul_7990a369e275 {p : Type} [Fintype p] (X Z : Matrix p p E) : (X * Z).map σ = X.map σ * Z.map σ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Afc».«mapσ_mul» := P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul_7990a369e275
