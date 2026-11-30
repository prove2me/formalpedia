-- Prove2me | solution 1 for OAI.BalancedTransport.Geometry.fullMixedD_eq_mixedD
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T05:21:06.957346+00:00
-- url     : https://prove2.me/submissions/bacb0781-e10c-4a0d-824e-8db1fa55803e

-- Generated from openai/math@1581d4c lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/FieldBounds.lean:L28-L42
-- (upload_full_project.md Phase 4): solution for node OAI.BalancedTransport.Geometry.fullMixedD_eq_mixedD. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds

-- ---- from OAI.MathematicalPhysics.NavierStokes.BalancedTransport.TimeRegularity ----
namespace OAI

noncomputable section
namespace BalancedTransport.Geometry
open scoped Topology
open Filter Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem JointSmooth.spaceD {f : Field F} (hf : JointSmooth f) (i : Fin 3) :
    JointSmooth (spaceD i f) := by
  have hh : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : (ℝ × Space) × Space => f z.1.1 z.2) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact hh.fderiv_apply contDiff_snd contDiff_const (by simp)

end BalancedTransport.Geometry
end

end OAI

-- ---- from OAI.MathematicalPhysics.NavierStokes.BalancedTransport.FieldBounds ----
namespace OAI

noncomputable section
namespace BalancedTransport.Geometry
open scoped Topology
open Filter Set
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma JointSmooth.fullMixedD {v : Field F} (hv : JointSmooth v) (a : MultiIndex) :
    JointSmooth (fullMixedD a v) := by
  induction a with
  | nil => exact hv
  | cons i a ha =>
      cases i with
      | none => exact ha.fullTimeD
      | some i => exact ha.spaceD i

lemma JointSmooth.timeSlice {v : Field F} (hv : JointSmooth v) (x : Space) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t => v t x) := hv.comp (contDiff_id.prodMk contDiff_const)

lemma fullMixedD_eq_mixedD {v : Field F} (hv : JointSmooth v) (a : MultiIndex)
    (t : ℝ) (ht : 0 ≤ t) (x : Space) : fullMixedD a v t x = mixedD a v t x := by
  induction a generalizing t x with
  | nil => rfl
  | cons i a ha =>
    cases i with
    | none =>
      change deriv (fun s => fullMixedD a v s x) t =
        derivWithin (fun s => mixedD a v s x) (Ici 0) t
      rw [← derivWithin_congr (s := Ici (0 : ℝ)) (fun s hs => ha s hs x) (ha t ht x)]
      exact (((hv.fullMixedD a).timeSlice x).differentiable (by simp) t).derivWithin
        (uniqueDiffOn_Ici 0 t ht) |>.symm
    | some i =>
      change fderiv ℝ (fullMixedD a v t) x _ = fderiv ℝ (mixedD a v t) x _
      rw [show fullMixedD a v t = mixedD a v t from funext (ha t ht)]

end BalancedTransport.Geometry
end

end OAI

-- ---- platform node ----
open OAI OAI.BalancedTransport OAI.BalancedTransport.Geometry
open scoped Topology
open Filter Set


theorem solution : type_of% @_root_.OAI.BalancedTransport.Geometry.fullMixedD_eq_mixedD := @_root_.OAI.BalancedTransport.Geometry.fullMixedD_eq_mixedD
