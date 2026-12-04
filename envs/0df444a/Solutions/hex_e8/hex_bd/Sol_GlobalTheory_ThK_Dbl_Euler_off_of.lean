-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Euler.off_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:05:20.676797+00:00
-- url     : https://prove2.me/submissions/070b0730-6554-43db-a0a5-5ca1659a1623

import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_7c.hex_c5.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerA
import Definitions.hex_e3.hex_0f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerB
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {g : UA σ Y.J} (h : prj v g = 1) : OffAt v g := by
  have e : idem v • (mat g - 1) = 0 := by rw [← cut_sub, show cut (idem v) (mat g) = 1 from congrArg mat h, sub_self]
  have c : ∀ x : AE F E, compFin F E v (idem v • x) = compFin F E v x := fun x => by
    rw [Algebra.smul_def, map_mul, show compFin F E v (algebraMap _ _ (idem v)) = evFin F v (idem v) ⊗ₜ 1 from rfl, ev_self]
    exact one_mul _
  rw [OffAt, ← Matrix.map_one (compFin F E v) (map_zero _) (map_one _)]
  ext i j
  have := c ((mat g - 1) i j)
  rw [show idem v • (mat g - 1) i j = 0 from congrFun (congrFun e i) j, map_zero, Matrix.sub_apply, map_sub] at this
  exact sub_eq_zero.1 this.symm
end GlobalTheory.ThK.Dbl.Euler
