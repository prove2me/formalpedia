-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Avac.vacK_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:22:23.609624+00:00
-- url     : https://prove2.me/submissions/780afee3-192d-48d9-a834-88cd476152b3

import Definitions.hex_51.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_CwInvIota
import Definitions.hex_57.hex_30.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_ContinuousIns
import Definitions.hex_7c.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_VacuumIwasawa_VacTop
import Theorems.hex_ed.hex_e6.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_K__6a30dee2f894
import Theorems.hex_47.hex_50.Thm_P2M_PositivityTheory_SiegelWeilFormula_Avac_vac_res__be004d6cf542
import Theorems.hex_d3.hex_0e.Thm_PositivityTheory_SiegelWeilFormula_Avac_vac_le_fock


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
namespace PositivityTheory.SiegelWeilFormula.Avac
theorem _root_.solution (hT : TAll) (hF : FockMem) (hO : LocOpEx) (hI : LocInst) (hA : FinAct) : VacK := by
  intro F E _ _ _ _ _ σ d R
  exact ⟨vac_K' hT hF hO hI hA R, vac_le_fock R, fun L R' => vac_res' L hT hF R R'⟩
end PositivityTheory.SiegelWeilFormula.Avac
