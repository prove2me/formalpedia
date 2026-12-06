-- Prove2me | Theorems.hex_3e.hex_e6.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__9f5ddfaf8d2f
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__9f5ddfaf8d2f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:44:21.690145+00:00
-- url     : https://prove2.me/theorems/3ee6aa4e-6e71-5655-9493-2bcf4199d64c
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 in Frame s M  9f5ddfaf8d2f: P2 M Positivity Theory Siegel Weil Formula Act C5 in Frame s M  9f5ddfaf8d2f
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 in Frame s M  9f5ddfaf8d2f construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 in Frame s M  9f5ddfaf8d2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ProjectedBlockUpperSum.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ProjectedBlockUpperSum.lean#L145-L150

import Definitions.hex_3e.hex_43.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_EllA
import Definitions.hex_80.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ProjectedBlockUpperSum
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

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__9f5ddfaf8d2f (b : Fin L.n → AE F E) : inFrame d.b (sM R L b) = bMat (sB R L b) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«inFrame_sM'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_inFrame_sM__9f5ddfaf8d2f
