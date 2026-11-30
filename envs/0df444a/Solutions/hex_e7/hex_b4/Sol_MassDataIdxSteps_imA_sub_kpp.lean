-- Prove2me | solution 1 for MassDataIdxSteps.imA_sub_kpp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:22.177153+00:00
-- url     : https://prove2.me/submissions/c5ca6fad-0217-4ea8-977f-3ecf0ae4b57e

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Theorems.hex_17.hex_8d.Thm_MassDataIdxSteps_imA_inMod_glob
import Theorems.hex_07.hex_2b.Thm_P2M_MassDataIdxSteps_imA_vecV_mulVec__1b03f81a41a4
import Theorems.hex_df.hex_10.Thm_PI_MassDataKppVolLemmas_Bridge_mem_Kf_iff
import Theorems.hex_3c.hex_36.Thm_PI_MassDataKppVolLemmas_Bridge_tf_surjective
import Theorems.hex_17.hex_ee.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_ne
import Theorems.hex_cf.hex_d1.Thm_PI_MassDataKppVolLemmas_LocIdxLift_piV_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) : {y | y ∈ KvX X p ∧ LocCong X p y} ⊆ KppX X hb p := by
  rintro y ⟨hy, h1, h2, h3⟩
  obtain ⟨x, hx⟩ := Bridge_tf_surjective X.B.I hb (liftHA X.B.I p.1 y)
  have hcomp : ∀ v, v ≠ p.1 → piV X.B.I v (tf X.B.I hb x) = 1 := fun v h => by
    rw [hx, LocIdxLift_piV_ne X.B.I p.1 v h]
  have hsame : piV X.B.I p.1 (tf X.B.I hb x) = y := by rw [hx, LocIdxLift_piV_same]
  have hsupp : ∀ w, ∀ v, v ≠ p.1 → PI.FinKW.vecV X.B.I v ((X.B.I.fmat x - 1) *ᵥ w) = 0 := by
    intro w v hv
    rw [imA_vecV_mulVec' X hb, hcomp v hv]
    have : ((HA.mat (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (1 : HA (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J) :
        GL (Fin X.B.I.n) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)) :
        Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E)) = 1 := rfl
    rw [this, sub_self, Matrix.zero_mulVec]
  have hloc : ∀ w, PI.FinKW.vecV X.B.I p.1 ((X.B.I.fmat x - 1) *ᵥ w) =
      (((HA.mat (Fv X.B.I.F p.1) X.B.I.cm.sig X.B.I.J y :
        GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) :
        Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) - 1) *ᵥ
        PI.FinKW.vecV X.B.I p.1 w := by
    intro w; rw [imA_vecV_mulVec' X hb, hsame]
  have hxK : x ∈ X.B.I.Kset := by
    rw [← Bridge_mem_Kf_iff X.B.I hb, Kf, Subgroup.mem_iInf]
    intro v
    show HA.mat (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (piV X.B.I v (tf X.B.I hb x)) ∈
      Kloc v (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E))
    by_cases h : v = p.1
    · subst h; rw [hsame]; exact hy
    · rw [hcomp v h]; exact (Kloc v _).one_mem
  have hc : K2cong X.B.I X.B.g X.e0 X.z0 X.bw x := by
    refine ⟨fun a => ?_, ?_, fun i => ?_⟩
    · apply imA_inMod_glob X p _ _ _ (hsupp _)
      rw [hloc, Set.image_image]; exact h1 a
    · apply imA_inMod_glob X p _ _ _ (hsupp _)
      rw [hloc, ← Set.range_comp]; exact h2
    · apply imA_inMod_glob X p _ _ _ (hsupp _)
      rw [hloc, Set.image_union, Set.image_image, ← Set.range_comp]; exact h3 i
  exact ⟨tf X.B.I hb x, ⟨x, ⟨hxK, hc⟩, rfl⟩, hsame⟩
end MassDataIdxSteps
