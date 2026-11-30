-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:40.214673+00:00
-- url     : https://prove2.me/submissions/fd7c50cd-a743-41fc-afbd-a39a5258947a

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration
import Definitions.hex_2a.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_FilRZero
import Definitions.hex_25.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_MemOfMulIsU
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K}
variable {G : Model l K → Prop}
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution {M : Model l K} {n : ℕ} (A : Set (Module.Dual ℚ_[l] (M.V n)))
    (hA : Submodule.span ℚ_[l] A = ⊤) (T : R.B → Prop) (h0 : T 0) (hadd : ∀ x y, T x → T y → T (x + y))
    (hsmul : ∀ (c : ℚ_[l]) x, T x → T (R.q c * x)) {a : ℕ} (b : Module.Basis (Fin a) ℚ_[l] (M.V n))
    (z : Fin a → R.B) (h : ∀ f ∈ A, T (∑ k, z k * R.q (f (b k)))) : ∀ k, T (z k) := by
  intro k0
  have hall : ∀ f ∈ Submodule.span ℚ_[l] A, T (∑ k, z k * R.q (f (b k))) := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => T (∑ k, z k * R.q (f (b k)))) ?_ ?_ ?_ ?_ hf
    · exact fun f hf => h f hf
    · simpa using h0
    · intro f f' _ _ h1 h2
      simp only [LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib]
      exact hadd _ _ h1 h2
    · intro c f _ h1
      have e : ∑ k, z k * R.q ((c • f) (b k)) = R.q c * ∑ k, z k * R.q (f (b k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [LinearMap.smul_apply, smul_eq_mul, map_mul]
        ring
      show T (∑ k, z k * R.q ((c • f) (b k)))
      rw [e]
      exact hsmul c _ h1
  have := hall (b.coord k0) (by rw [hA]; trivial)
  have e : ∑ k, z k * R.q (b.coord k0 (b k)) = z k0 := by
    rw [Finset.sum_eq_single k0]
    · simp
    · intro k _ hk
      simp [Module.Basis.coord_apply, hk]
    · simp
  rwa [e] at this
end CrystallineSemistableComparison.Inj
