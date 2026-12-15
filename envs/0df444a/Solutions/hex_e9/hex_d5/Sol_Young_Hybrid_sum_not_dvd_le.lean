-- Prove2me | solution 1 for Young.Hybrid.sum_not_dvd_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:47:02.880064+00:00
-- url     : https://prove2.me/submissions/8d8ec6a6-7920-4f0f-a6e6-9b5e62451960

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_26.hex_37.Thm_Young_Hybrid_continuous_lamK
import Theorems.hex_76.hex_c8.Thm_Young_Hybrid_continuous_lamTheta
import Theorems.hex_59.hex_65.Thm_Young_Hybrid_dualBound_of_genBound
import Theorems.hex_9d.hex_86.Thm_Young_Hybrid_genBound_lamPsi
import Theorems.hex_54.hex_9a.Thm_Young_Hybrid_mul_fam
import Theorems.hex_27.hex_57.Thm_Young_Hybrid_norm_add_sq_le_prime
import Theorems.hex_b4.hex_f5.Thm_Young_Hybrid_norm_char_eq_one
import Theorems.hex_ad.hex_a7.Thm_Young_Hybrid_prodChar_apply
import Theorems.hex_b7.hex_92.Thm_Young_Hybrid_youngBound_iff
import Mathlib

/-!
# Monotonicity of `Δ` in `Q` (Young's Lemma 2.2)

If `Ps` is a set of primes `p ≥ P > 2`, none dividing `k`, with
`|Ps| log P ≥ 2 (log N + 2 log Q)`, and `Δ(Qp, k, T, N) ≤ D` for every `p ∈ Ps`, then
`Δ(Q, k, T, N) ≤ 4D` (`youngBound_of_mul_prime_Q`).

The proof is Young's, in the dual form: average over `p ∈ Ps`; the pairs with `p ∣ ab` and the
moduli with `p ∣ q` are rare and cost at most `Δ(Q, k, T, N)/2`; for the rest, fix one primitive
`ψ` mod `p`.  Multiplying by `ψ(a) \bar ψ(b)` (of modulus `1` when `p ∤ ab`) turns `λ_{χθ}` into
`λ_{(χψ)θ}`, and `(q, χ) ↦ (qp, χψ)` maps the family at level `Q` injectively into the family at
level `Qp` (`isPrimitive_prodChar`, `prodChar_injective_left`).  Unlike Young, we need only one
`ψ` for each `p`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {k : ℕ} {Θ : ThetaSel}

/-! ### Generalities on the family -/

theorem fam_filter_add {M : Type*} [AddCommMonoid M] (Qs : Finset ℕ) (P : ℕ → Prop)
    [DecidablePred P] (f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → M) :
    fam (Qs.filter P) k f + fam (Qs.filter (fun q ↦ ¬ P q)) k f = fam Qs k f := by
  unfold fam
  exact sum_filter_add_sum_filter_not _ _ _

theorem fam_mono_set {Qs Qs' : Finset ℕ} (h : Qs' ⊆ Qs)
    {f : (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ}
    (hf : ∀ q χ θ, 0 ≤ f q χ θ) : fam Qs' k f ≤ fam Qs k f := by
  unfold fam
  exact sum_le_sum_of_subset_of_nonneg h fun q _ _ ↦
    sum_nonneg fun χ _ ↦ sum_nonneg fun θ _ ↦ hf q χ θ

theorem genBound_mono_set {Qs Qs' : Finset ℕ} (h : Qs' ⊆ Qs) {T N D : ℝ} {Λ : Kern k}
    (hb : GenBound Qs k T N Λ D) : GenBound Qs' k T N Λ D := fun α ↦
  (fam_mono_set h fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).trans (hb α)

theorem betaNormSq_mono_set {Qs Qs' : Finset ℕ} (h : Qs' ⊆ Qs) (T : ℝ) (β : Coef k) :
    betaNormSq Qs' k T β ≤ betaNormSq Qs k T β :=
  fam_mono_set h fun _ _ _ ↦ setIntegral_nonneg_of_ae_restrict
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)





/-! ### Twisting by `ψ` mod `p` -/



theorem continuous_lamPsi (Θ : ThetaSel) {p : ℕ} (ψ : DirichletCharacter ℂ p) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (θ : DirichletCharacter ℂ k) (x : ℕ × ℕ) :
    Continuous fun t ↦ lamPsi (k := k) Θ ψ q χ θ t x :=
  continuous_lamTheta Θ _ θ x

theorem lam_prodChar {q p : ℕ} (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ p)
    (θ : DirichletCharacter ℂ k) (t : ℝ) (x : ℕ × ℕ) :
    lam (prodChar χ ψ) θ t x = (ψ x.1 * (starRingEnd ℂ) (ψ x.2)) * lam χ θ t x := by
  unfold lam
  rw [prodChar_apply, prodChar_apply]
  simp only [map_mul]
  ring

theorem lamΘ_prodChar (Θ : ThetaSel) {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (ψ : DirichletCharacter ℂ p) (θ : DirichletCharacter ℂ k) (t : ℝ) (x : ℕ × ℕ) :
    lamΘ Θ (prodChar χ ψ) θ t x = (ψ x.1 * (starRingEnd ℂ) (ψ x.2)) * lamΘ Θ χ θ t x := by
  classical
  unfold lamΘ
  split_ifs
  · exact lam_prodChar χ ψ θ t x
  · simp

theorem dualVec_lamPsi (Θ : ThetaSel) {p : ℕ} (ψ : DirichletCharacter ℂ p) (Qs : Finset ℕ) (T : ℝ)
    (β : Coef k) (x : ℕ × ℕ) :
    dualVec Qs k T (lamPsi Θ ψ) β x =
      (ψ x.1 * (starRingEnd ℂ) (ψ x.2)) * dualVec Qs k T (lamK Θ k) β x := by
  unfold dualVec
  rw [mul_fam]
  unfold fam
  refine sum_congr rfl fun q _ ↦ sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  beta_reduce
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [lamPsi, lamK, lamΘ_prodChar]
  ring





/-! ### The argument -/





end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ} {Θ : ThetaSel}

/-- The dual inequality behind Lemma 2.2, for one prime `p`. -/
theorem solution {Q T N D Δ₀ : ℝ} {p : ℕ} (hp : p.Prime) (hpk : ¬ p ∣ k)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ.IsPrimitive) (hD : 0 ≤ D) (hΔ0 : 0 ≤ Δ₀)
    (hb : YoungBound Θ (Q * p) k T N D) (hΔ : YoungBound Θ Q k T N Δ₀) (β : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) :
    ∑ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2), ‖dualVec (moduli Q k) k T (lamK Θ k) β x‖ ^ 2 ≤
      2 * D * betaNormSq (moduli Q k) k T β +
        2 * Δ₀ * betaNormSq ((moduli Q k).filter (fun q ↦ p ∣ q)) k T β := by
  set Snot := (moduli Q k).filter (fun q ↦ ¬ p ∣ q)
  set Sdvd := (moduli Q k).filter (fun q ↦ p ∣ q)
  have hsplit : ∀ x, dualVec (moduli Q k) k T (lamK Θ k) β x =
      dualVec Sdvd k T (lamK Θ k) β x + dualVec Snot k T (lamK Θ k) β x := fun x ↦
    (fam_filter_add (moduli Q k) (fun q ↦ p ∣ q) _).symm
  have d1 : DualBound Snot k T N (lamPsi Θ ψ) D :=
    dualBound_of_genBound (continuous_lamPsi Θ ψ) hD (genBound_lamPsi hp hpk hψ hb)
  have d2 : DualBound Sdvd k T N (lamK Θ k) Δ₀ :=
    dualBound_of_genBound (continuous_lamK Θ k) hΔ0
      (genBound_mono_set (filter_subset _ _) (youngBound_iff.1 hΔ))
  have hpt : ∀ x ∈ (pairs N).filter (fun x ↦ ¬ p ∣ x.1 * x.2),
      ‖dualVec (moduli Q k) k T (lamK Θ k) β x‖ ^ 2 ≤
        2 * ‖dualVec Snot k T (lamPsi Θ ψ) β x‖ ^ 2 + 2 * ‖dualVec Sdvd k T (lamK Θ k) β x‖ ^ 2 := by
    intro x hx
    rw [mem_filter] at hx
    have ha : ¬ p ∣ x.1 := fun h ↦ hx.2 (Dvd.dvd.mul_right h _)
    have hb' : ¬ p ∣ x.2 := fun h ↦ hx.2 (Dvd.dvd.mul_left h _)
    have hn : ‖dualVec Snot k T (lamPsi Θ ψ) β x‖ = ‖dualVec Snot k T (lamK Θ k) β x‖ := by
      rw [dualVec_lamPsi, norm_mul, norm_mul, Complex.norm_conj,
        norm_char_eq_one ψ ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm,
        norm_char_eq_one ψ ((Nat.Prime.coprime_iff_not_dvd hp).2 hb').symm]
      ring
    rw [hsplit, hn, add_comm]
    exact norm_add_sq_le_prime _ _
  refine (sum_le_sum hpt).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := d1 β hβ
  have h2 := d2 β hβ
  have h3 := betaNormSq_mono_set (filter_subset (fun q ↦ ¬ p ∣ q) (moduli Q k)) T β
  have := mul_le_mul_of_nonneg_left h3 hD
  nlinarith
