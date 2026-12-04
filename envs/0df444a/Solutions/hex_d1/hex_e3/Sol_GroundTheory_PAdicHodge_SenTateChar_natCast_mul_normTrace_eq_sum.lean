-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.natCast_mul_normTrace_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:52:15.68171+00:00
-- url     : https://prove2.me/submissions/b7e566f6-672b-4ecf-aa40-338594917d4d

import Mathlib
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Theorems.hex_39.hex_43.Thm_GroundTheory_PAdicHodge_SenTateChar_stepEmb_injective
import Theorems.hex_e2.hex_34.Thm_GroundTheory_PAdicHodge_SenTateChar_stepEmb_surjective
import Theorems.hex_6c.hex_1f.Thm_GroundTheory_PAdicHodge_SenTateChar_finiteDimensional_extendScalars_of_le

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
include hMM' hτM hτp hτ1 hgen
omit [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {y : PadicAlgCl p} (hy : y ∈ M') :
    (p : PadicAlgCl p) * normTrace M y = ∑ j ∈ Finset.range p, (τ ^ j) y := by
  have := finiteDimensional_extendScalars_of_le (M := M) (M' := M') (hMM' := hMM')
  set E := IntermediateField.extendScalars hMM'
  let e : Fin p → (E →ₐ[M] PadicAlgCl p) := fun j => stepEmb hMM' hτM j.1
  have he : Function.Bijective e := by
    refine ⟨fun i j h => Fin.ext (stepEmb_injective hτM hτp hτ1 i.2 j.2 h), fun φ => ?_⟩
    obtain ⟨j, hj, hφ⟩ := stepEmb_surjective hτM hτp hgen φ
    exact ⟨⟨j, hj⟩, hφ⟩
  have hcard : Module.finrank M E = p := by
    rw [← AlgHom.card M E (PadicAlgCl p), ← Fintype.card_of_bijective he, Fintype.card_fin]
  set y' : E := ⟨y, hy⟩
  have hyy : y = algebraMap E (PadicAlgCl p) y' := rfl
  have htr := trace_eq_sum_embeddings (K := M) (L := E) (PadicAlgCl p) (x := y')
  have hsum : ∑ σ : E →ₐ[M] PadicAlgCl p, σ y' = ∑ j ∈ Finset.range p, (τ ^ j) y := by
    rw [← Fintype.sum_bijective e he (fun j => e j y') (fun σ => σ y') (fun _ => rfl),
      ← Fin.sum_univ_eq_sum_range (fun j => (τ ^ j) y)]
    rfl
  have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [normTrace, hyy, normTraceF_eq_trace_div M E y', hcard, map_div₀, htr, hsum, map_natCast,
    mul_div_cancel₀ _ hp0]
  rfl
end GroundTheory.PAdicHodge.SenTateChar
