-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_mul_mem_range_335d48c97c90
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:32.432138+00:00
-- url     : https://prove2.me/submissions/628ed842-59de-4723-9243-90ad6b3b8f3d

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_34.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_linPointMap_graphSecond_9cd6f271339f
import Theorems.hex_ac.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_C_mul_u_mem_08dbcb2bac0f
import Theorems.hex_30.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_X_some_eq_50fe368668bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {m : ℕ} (α : T → k) (M : T → Fin m → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (hM : LinFormsIndep M) (q : MvPolynomial (Option (Fin m)) k) :
    ∃ N : ℕ, ∀ x : k, C x * X none ^ (N + 1) * q ∈ (linPointMap α M).range := by
  set R := (linPointMap α M).range
  have hu : (X none : MvPolynomial (Option (Fin m)) k) ∈ R := by
    have := C_mul_u_mem α M hα 1
    rwa [map_one, one_mul] at this
  have mono : ∀ (q : MvPolynomial (Option (Fin m)) k) (N : ℕ), (∀ x : k, C x * X none ^ (N + 1) * q ∈ R) →
      ∀ d, ∀ x : k, C x * X none ^ (N + d + 1) * q ∈ R := by
    intro q N hN d
    induction d with
    | zero => simpa using hN
    | succ d ih =>
      intro x
      have := R.mul_mem hu (ih x)
      convert this using 1
      ring
  induction q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun x => ?_⟩
    convert C_mul_u_mem α M hα (x * a) using 1
    rw [C_mul]
    ring
  | add p q hp hq =>
    obtain ⟨N₁, h₁⟩ := hp
    obtain ⟨N₂, h₂⟩ := hq
    refine ⟨N₁ + N₂, fun x => ?_⟩
    rw [mul_add]
    refine R.add_mem (mono p N₁ h₁ N₂ x) ?_
    have := mono q N₂ h₂ N₁ x
    rwa [add_comm N₂ N₁] at this
  | mul_X p v hp =>
    obtain ⟨N, hN⟩ := hp
    refine ⟨N, fun x => ?_⟩
    cases v with
    | none =>
      have := R.mul_mem (hN x) hu
      convert this using 1
      ring
    | some j =>
      obtain ⟨c, hc⟩ := X_some_eq M hM j
      have : C x * X none ^ (N + 1) * (p * X (some j)) =
          ∑ t, (C (x * c t) * X none ^ (N + 1) * p) * linPointMap α M (graphSecond t) := by
        rw [hc, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [linPointMap_graphSecond, C_mul]
        ring
      rw [this]
      exact sum_mem fun t _ => R.mul_mem (hN _) (RingHom.mem_range_self _ _)
end GroundTheory.Heights₂.Heights.LinearPrimeSection
