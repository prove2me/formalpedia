-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.isClosed_eqA
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:32:12.512881+00:00
-- url     : https://prove2.me/submissions/fbc1fad9-83fe-4aca-aa1b-ff94fa17389d

import Definitions.hex_14.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ExistsDenLattice
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI.IwaMeasEx.Wau IsDedekindDomain NumberField
open scoped TensorProduct
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain NumberField Formalism.MainNotions.S Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] {B : Type} [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
theorem _root_.solution [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] {X : Type*} [TopologicalSpace X]
    {f g : X → E ⊗[F] B} (hf : CtsA b f) (hg : CtsA b g) : IsClosed {p | f p = g p}  := by
  have inv : ∀ x : E ⊗[F] B, PI.IwaMeasEx.Wau.emb b (PI.IwaMeasEx.Wau.coord b x) = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp [PI.IwaMeasEx.Wau.emb]
    | tmul e a =>
      unfold PI.IwaMeasEx.Wau.emb PI.IwaMeasEx.Wau.coord
      simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply]
      conv_rhs => rw [← b.sum_repr e]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [TensorProduct.smul_tmul]
    | add x y hx hy =>
      have : PI.IwaMeasEx.Wau.emb b (PI.IwaMeasEx.Wau.coord b (x + y)) = PI.IwaMeasEx.Wau.emb b (PI.IwaMeasEx.Wau.coord b x) + PI.IwaMeasEx.Wau.emb b (PI.IwaMeasEx.Wau.coord b y) := by
        unfold PI.IwaMeasEx.Wau.emb
        rw [map_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by rw [Pi.add_apply, TensorProduct.tmul_add])
      rw [this, hx, hy]
  have inj : Function.Injective (PI.IwaMeasEx.Wau.coord (B := B) b) := fun x y h => by
    rw [← inv x, ← inv y, h]
  have e : {p | f p = g p} = {p | PI.IwaMeasEx.Wau.coord b (f p) = PI.IwaMeasEx.Wau.coord b (g p)} := by
    ext p; exact ⟨fun h => congrArg _ h, fun h => inj h⟩
  rw [e]
  exact isClosed_eq hf hg

