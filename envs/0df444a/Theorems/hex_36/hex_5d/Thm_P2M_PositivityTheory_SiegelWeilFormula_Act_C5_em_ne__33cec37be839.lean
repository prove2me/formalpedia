-- Prove2me | Theorems.hex_36.hex_5d.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_em_ne__33cec37be839
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_em_ne__33cec37be839
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:45:31.912489+00:00
-- url     : https://prove2.me/theorems/365d34ba-462b-581c-883a-dbdd0f6dcf07
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 em ne  33cec37be839: P2 M Positivity Theory Siegel Weil Formula Act C5 em ne  33cec37be839
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 em ne  33cec37be839 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 em ne  33cec37be839 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/EisensteinRationalInvariantReindex.lean#L94-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/EisensteinRationalInvariantReindex.lean#L94-L94

import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
import Definitions.hex_08.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MemStabiliserIffFrameLowerBlock
import Definitions.hex_e7.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EisensteinRationalInvariantReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
variable {R : RD d} {L : LD d}
variable {nb : nA σ d.Y d.b → d.G} {uM : (Fin L.n → AE F E) → d.G} {nb' : nA σ L.Y L.b → G2 σ L.Y} {w₁ : d.G}
  {cM : (Fin L.n → AE F E) × AF F → d.G} {δ : E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_em_ne__33cec37be839 (L : LD d) (j : Fin L.n) : L.i₀ ≠ L.em j := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«em_ne'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_em_ne__33cec37be839
