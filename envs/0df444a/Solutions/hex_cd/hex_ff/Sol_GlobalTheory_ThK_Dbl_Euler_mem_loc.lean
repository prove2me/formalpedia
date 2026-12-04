-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.mem_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:48:40.474372+00:00
-- url     : https://prove2.me/submissions/2bea7f89-389f-4992-8450-03c5ae393de7

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ea.hex_37.Thm_GlobalTheory_ThK_Dbl_Euler_at_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {Y : Spc F E n} {v : Pl F}
namespace GlobalTheory.ThK.Dbl.Euler
theorem _root_.solution {g : UA σ Y.J} : g ∈ locGrp σ Y v ↔ prj v g = g := by
  have e : ∀ g : UA σ Y.J, g ∈ UAt σ Y (evFin F v) ↔ prj v g = g := fun g =>
    at_iff.trans (cut_eq.symm.trans ⟨fun h => Subtype.ext (Units.ext h), fun h => congrArg mat h⟩)
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure ((e g).2 h)⟩
  exact (Subgroup.closure_le ((prj v).eqLocus (MonoidHom.id _))).2 (fun g hg => (e g).1 hg) h
end GlobalTheory.ThK.Dbl.Euler
