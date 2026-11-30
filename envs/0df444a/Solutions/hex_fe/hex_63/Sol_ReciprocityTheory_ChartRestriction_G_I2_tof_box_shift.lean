-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.tof_box_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:21:29.57169+00:00
-- url     : https://prove2.me/submissions/6bc2bda2-d497-4efe-a7da-ed2a42c8a7f4

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Theorems.hex_2a.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_I2_tof_torLift_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
private theorem measurePreserving_coe_unitAddCircle_restrict_Ioc :
    MeasurePreserving (fun x : ℝ => (x : UnitAddCircle)) (volume.restrict (Set.Ioc (0 : ℝ) 1))
      (volume : Measure UnitAddCircle) := by
  have h := AddCircle.measurePreserving_mk (1 : ℝ) 0
  rw [zero_add] at h
  convert h using 1
  all_goals (try (rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]))
  all_goals (try rfl)
private theorem measurePreserving_torMk_restrict_Ioc (d : ℕ) :
    MeasurePreserving (tof_torMk d)
      ((volume : Measure (Fin d → ℝ)).restrict {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1})
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have hbox : {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi (fun _ : Fin d => Set.Ioc (0 : ℝ) 1) := by
    ext x
    simp
  rw [hbox, show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi]
  first
  | exact measurePreserving_pi _ _ (fun _ => measurePreserving_coe_unitAddCircle_restrict_Ioc)
  | exact measurePreserving_pi (fun _ => measurePreserving_coe_unitAddCircle_restrict_Ioc)
private theorem integral_torus_eq_setIntegral_Ioc_torMk {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] (g : UnitAddTorus (Fin d) → E) (hg : Continuous g) :
    ∫ t, g t = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, g (tof_torMk d x) := by
  have hmp := measurePreserving_torMk_restrict_Ioc d
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {d : ℕ} (F : (Fin d → ℝ) → ℂ) (hF : Continuous F)
    (hper : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ), F (x + fun i => (n i : ℝ)) = F x)
    (s : Fin d → ℝ) :
    ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F (x + s) =
      ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F x := by
  obtain ⟨f, hfx⟩ : ∃ f : C(UnitAddTorus (Fin d), ℂ), ∀ y, f (tof_torMk d y) = F y :=
    ⟨tof_torLift F hF hper, tof_torLift_mk F hF hper⟩
  have hadd : ∀ x : Fin d → ℝ, tof_torMk d x + tof_torMk d s = tof_torMk d (x + s) := by
    intro x
    funext i
    show ((x i : ℝ) : UnitAddCircle) + ((s i : ℝ) : UnitAddCircle) = ((x i + s i : ℝ) : UnitAddCircle)
    first
    | exact (QuotientAddGroup.mk_add _ _).symm
    | rfl
    | simp
  have e1 := integral_torus_eq_setIntegral_Ioc_torMk (fun t => f (t + tof_torMk d s))
    (f.continuous.comp (continuous_id.add continuous_const))
  have e2 := integral_torus_eq_setIntegral_Ioc_torMk (fun t => f t) f.continuous
  have e3 : ∫ t, f (t + tof_torMk d s) = ∫ t, f t := by
    first
    | exact integral_add_right_eq_self (fun t => f t) (tof_torMk d s)
    | (rw [show (fun t => f (t + tof_torMk d s)) = fun t => f (tof_torMk d s + t) from
          funext fun t => by rw [add_comm]]
       exact integral_add_left_eq_self (fun t => f t) (tof_torMk d s))
  calc ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F (x + s)
      = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, f (tof_torMk d x + tof_torMk d s) :=
        congrArg (integral _) (funext fun x => by simp only [hadd, hfx])
    _ = ∫ t, f (t + tof_torMk d s) := e1.symm
    _ = ∫ t, f t := e3
    _ = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, f (tof_torMk d x) := e2
    _ = ∫ x in {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1}, F x :=
        congrArg (integral _) (funext fun x => hfx x)
end ReciprocityTheory.ChartRestriction.G.I2
