-- Prove2me | Theorems.hex_47.hex_50.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_res__be004d6cf542
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_res__be004d6cf542
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:53:25.78549+00:00
-- url     : https://prove2.me/theorems/4750881e-c4f6-5345-aa5a-e7eb3825a7a0
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Avac vac res  be004d6cf542: P2 M Positivity Theory Siegel Weil Formula Avac vac res  be004d6cf542
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Avac vac res  be004d6cf542 construction uses the P2 M Positivity Theory Siegel Weil Formula Avac vac res  be004d6cf542 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/ContinuousIns.lean#L113-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/VacuumIwasawa/ContinuousIns.lean#L113-L122

import Definitions.hex_38.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_VacCut
import Definitions.hex_92.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_FrameLin
import Definitions.hex_57.hex_30.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ContinuousIns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Avac
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)

theorem P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_res__be004d6cf542 (hT : TAll) (hF : FockMem) (R : RD d) (R' : RD L.sd) :
    ∀ Φ ∈ d.sch, d.T Φ ∈ R.vac → ∃ Φ', L.IsRes Φ Φ' ∧ L.sd.T Φ' ∈ R'.vac := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Avac».«vac_res'» := P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_res__be004d6cf542
