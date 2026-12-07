-- Prove2me | Theorems.hex_32.hex_a4.Thm_P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__d568b90ce4c7
-- name    : P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__d568b90ce4c7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:23.994417+00:00
-- url     : https://prove2.me/theorems/32a435b7-5d9c-5231-ad19-ab74fb426fdf
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  d568b90ce4c7: P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  d568b90ce4c7
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  d568b90ce4c7 construction uses the P2 M Positivity Theory Siegel Weil Formula Theta Dict R is Places th W  d568b90ce4c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/Places.lean#L89-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaPlaces/Places.lean#L89-L106

import Definitions.hex_92.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_RelReal
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_f6.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaPlaces_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.ThetaDictR
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__d568b90ce4c7 (B : Base F E) (hB : B.IsGood σ) : Gen.IsPlaces σ B.ψ (thW B) (fun _ => -1) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«ThetaDictR».«isPlaces_thW'» := P2M_PositivityTheory_SiegelWeilFormula_ThetaDictR_isPlaces_thW__d568b90ce4c7
