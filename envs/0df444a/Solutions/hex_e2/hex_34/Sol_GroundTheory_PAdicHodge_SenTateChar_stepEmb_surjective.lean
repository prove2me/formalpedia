-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.stepEmb_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:36:00.011487+00:00
-- url     : https://prove2.me/submissions/e829a47e-6a71-4896-ad38-951fcdc4f881

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Theorems.hex_17.hex_36.Thm_GroundTheory_PAdicHodge_SenTateChar_stepEmb_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel Polynomial Module
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K]
variable (M M' : IntermediateField K (PadicAlgCl p)) (hMM' : M ≤ M') [FiniteDimensional K M']
  {τ : Gal(PadicAlgCl p/K)} (hτM : τ ∈ M.fixingSubgroup)
  (hτp : τ ^ p ∈ M'.fixingSubgroup) (hτ1 : τ ∉ M'.fixingSubgroup)
  (hgen : ∀ σ ∈ M.fixingSubgroup, ∃ j : ℕ, ∀ y ∈ M', σ y = (τ ^ j) y)
variable {M M'} {hMM'}
omit [FiniteDimensional ℚ_[p] K] [FiniteDimensional K M']
include hτp hgen
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (φ : IntermediateField.extendScalars hMM' →ₐ[M] PadicAlgCl p) :
    ∃ j < p, stepEmb hMM' hτM j = φ := by
  set φ' := φ.liftNormal (PadicAlgCl p)
  have hbij : Function.Bijective φ' := Algebra.IsAlgebraic.algHom_bijective φ'
  let σ : Gal(PadicAlgCl p/K) := (AlgEquiv.ofBijective φ' hbij).restrictScalars K
  have hσ : σ ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro m hm
    change φ' (algebraMap M (PadicAlgCl p) ⟨m, hm⟩) = m
    rw [AlgHom.commutes]
    rfl
  obtain ⟨j, hj⟩ := hgen σ hσ
  have hp0 : 0 < p := hp.out.pos
  refine ⟨j % p, Nat.mod_lt _ hp0, ?_⟩
  ext y
  rw [stepEmb_apply]
  have h1 : φ y = φ' (y : PadicAlgCl p) := by
    have := AlgHom.liftNormal_commutes φ (PadicAlgCl p) y
    exact this.symm
  rw [h1]
  change (τ ^ (j % p)) (y : PadicAlgCl p) = σ y
  rw [hj y y.2]
  have e : τ ^ j = τ ^ (j % p) * (τ ^ p) ^ (j / p) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [e, AlgEquiv.mul_apply]
  congr 1
  exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (pow_mem hτp _) y y.2).symm
end GroundTheory.PAdicHodge.SenTateChar
