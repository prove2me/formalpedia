-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.limit_of_cauchy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:06.852504+00:00
-- url     : https://prove2.me/submissions/7a820f4a-190b-4fe0-8919-f704eac5613d

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.AlmostFinite
theorem _root_.solution {c : R} (hc : IsPrecomplete (Ideal.span {c}) R)
    {M : Type w} [AddCommGroup M] [Module R M] (N : Submodule R M) (hfg : N.FG) (a : ℕ)
    (hN : ∀ x : M, c ^ a • x ∈ N) (x : ℕ → M)
    (hx : ∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) :
    ∃ z : M, ∀ n, ∃ y, z - c ^ a • x n = c ^ n • y := by
  obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hfg
  choose y hy using hx
  have hr : ∀ n, ∃ r : Fin m → R, ∑ i, r i • g i = c ^ a • y n := by
    intro n
    have := hN (y n)
    rw [← hg] at this
    exact (Submodule.mem_span_range_iff_exists_fun R).1 this
  choose r hr using hr
  let S : Fin m → ℕ → R := fun i n => ∑ j ∈ Finset.range n, c ^ j * r j i
  have hmod : ∀ (u v : R) (n : ℕ),
      u ≡ v [SMOD ((Ideal.span {c}) ^ n • ⊤ : Submodule R R)] ↔ ∃ t, u - v = c ^ n * t := by
    intro u v n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨t, ht⟩; exact ⟨t, by rw [← ht, mul_comm]⟩
    · rintro ⟨t, ht⟩; exact ⟨t, by rw [ht, mul_comm]⟩
  have hlim : ∀ i, ∃ s : R, ∀ n, ∃ t, S i n - s = c ^ n * t := by
    intro i
    obtain ⟨L, hL⟩ := hc.prec' (S i) (fun {p q} hpq => by
      rw [hmod]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
      refine ⟨- ∑ j ∈ Finset.range d, c ^ j * r (p + j) i, ?_⟩
      simp only [S]
      rw [Finset.sum_range_add, mul_neg, Finset.mul_sum]
      simp only [pow_add, mul_assoc]
      ring)
    exact ⟨L, fun n => (hmod _ _ _).1 (hL n)⟩
  choose s t ht using hlim
  have hpart : ∀ n, c ^ a • x n = c ^ a • x 0 + ∑ i, S i n • g i := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      have h1 : c ^ a • x (n + 1) = c ^ a • x n + c ^ n • (c ^ a • y n) := by
        rw [smul_comm (c ^ n), ← smul_add, ← hy n]
        congr 1
        abel
      rw [h1, ih, ← hr n, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [S]
      rw [Finset.sum_range_succ, add_smul, mul_smul]
  refine ⟨c ^ a • x 0 + ∑ i, s i • g i, fun n => ⟨∑ i, (- t i n) • g i, ?_⟩⟩
  rw [hpart n, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← sub_smul, smul_smul, show s i - S i n = c ^ n * - t i n by
    rw [mul_neg, ← ht i n]; ring]
end GlobalTheory.CompanionTheory.AlmostFinite
