-- Prove2me | solution 1 for FiniteEnergyPlane.exists_fibre_coordinates_of_close_graphChart
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T15:30:02.711711+00:00
-- url     : https://prove2.me/submissions/b2a13c57-3066-4514-8495-b40e279ed399

import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib
import Theorems.hex_69.hex_b4.Thm_FiniteEnergyPlane_exists_bound_iteratedFDeriv_of_comp_eq
import Theorems.hex_a6.hex_5a.Thm_FiniteEnergyPlane_exists_zero_of_approximatesLinearOn_closedBall
import Theorems.hex_e6.hex_f3.Thm_FiniteEnergyPlane_exists_contDiffOn_compl_eqOn_closedBall_diff
import Theorems.hex_cc.hex_c8.Thm_FiniteEnergyPlane_graphChart_rescaled_bounds_closedBall



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Nat

/-- pointwise Faà di Bruno bound -/
theorem sec_comp_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {X : E → F} {q : E} {k : ℕ} {C D : ℝ} (hf : ContDiffAt ℝ k f (X q))
    (hX : ContDiffAt ℝ k X q) (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f (X q)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i X q‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => f (X y)) q‖ ≤ k ! * C * D ^ k := by
  have h1 : ∀ᶠ y in 𝓝 (X q), ContDiffAt ℝ k f y := hf.eventually (by simp)
  obtain ⟨V, hVs, hV, hqV⟩ := _root_.mem_nhds_iff.1 h1
  have h2 : ∀ᶠ y in 𝓝 q, ContDiffAt ℝ k X y ∧ X y ∈ V :=
    (hX.eventually (by simp)).and (hX.continuousAt.preimage_mem_nhds (hV.mem_nhds hqV))
  obtain ⟨U, hUs, hU, hqU⟩ := _root_.mem_nhds_iff.1 h2
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k) (N := k) (g := f) (f := X)
    (s := U) (t := V) (fun y hy => (show ContDiffAt ℝ k f y from hVs hy).contDiffWithinAt)
    (fun y hy => (show ContDiffAt ℝ k X y ∧ X y ∈ V from hUs hy).1.contDiffWithinAt) le_rfl hV.uniqueDiffOn hU.uniqueDiffOn
    (fun y hy => (show ContDiffAt ℝ k X y ∧ X y ∈ V from hUs hy).2) hqU (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV hqV]; exact hC i hi)
    (fun i hi1 hi => by rw [iteratedFDerivWithin_of_isOpen i hU hqU]; exact hD i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen k hU hqU] at key

theorem sec_prod_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {x : E} {k : ℕ} {K : ℝ} (hf : ContDiffAt ℝ k f x)
    (hg : ContDiffAt ℝ k g x) (h1 : ‖iteratedFDeriv ℝ k f x‖ ≤ K)
    (h2 : ‖iteratedFDeriv ℝ k g x‖ ≤ K) :
    ‖iteratedFDeriv ℝ k (fun y => (f y, g y)) x‖ ≤ K := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le h1 h2

theorem sec_compact_bound {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (Q : Set X) (hQ : IsCompact Q)
    (hg : ∀ p ∈ Q, ContDiffAt ℝ ∞ g p) (n : ℕ) :
    ∃ M : ℝ, ∀ p ∈ Q, ∀ k ≤ n, ‖iteratedFDeriv ℝ k g p‖ ≤ M := by
  have hk : ∀ k : ℕ, ∃ M : ℝ, ∀ p ∈ Q, ‖iteratedFDeriv ℝ k g p‖ ≤ M := fun k =>
    hQ.exists_bound_of_continuousOn fun p hp =>
      ((hg p hp).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
  choose M hM using hk
  refine ⟨∑ k ∈ Finset.range (n + 1), |M k|, fun p hp k hk => ?_⟩
  refine (hM k p hp).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun k => |M k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

/-- `(A, L) ↦ L ∘ A⁻¹`. -/
noncomputable def secInv (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : (E →L[ℝ] F) × (E →L[ℝ] G)) : F →L[ℝ] G := p.2.comp p.1.inverse

section
variable (E F G : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem secInv_contDiffAt (A : E →L[ℝ] F) (L : E →L[ℝ] G) (hA : Function.Bijective A) :
    ContDiffAt ℝ ∞ (secInv E F G) (A, L) := by
  let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hA.1)
    (LinearMap.range_eq_top.2 hA.2)
  have he : (e : E →L[ℝ] F) = A := by ext x; rfl
  have h0 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] F) → F →L[ℝ] E) A := by
    rw [← he]; exact contDiffAt_map_inverse e
  have h1 : ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.1.inverse) (A, L) :=
    ContDiffAt.comp (A, L) (g := ContinuousLinearMap.inverse)
      (f := fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.1) h0 contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : (E →L[ℝ] F) × (E →L[ℝ] G) => p.2) (A, L) := contDiffAt_snd
  exact ContDiffAt.clm_comp h2 h1

def secQ (K : ℝ) : Set ((E →L[ℝ] F) × (E →L[ℝ] G)) :=
  (closedBall 0 K ×ˢ closedBall 0 K) ∩ {p | ∀ v, ‖v‖ ≤ K * ‖p.1 v‖}

theorem secQ_compact [FiniteDimensional ℝ G] (K : ℝ) : IsCompact (secQ E F G K) := by
  haveI := FiniteDimensional.proper ℝ (E →L[ℝ] F)
  haveI := FiniteDimensional.proper ℝ (E →L[ℝ] G)
  refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right ?_
  simp only [setOf_forall]
  refine isClosed_iInter fun v => isClosed_le continuous_const ?_
  exact continuous_const.mul (continuous_fst.clm_apply continuous_const).norm

/-- `(A, L) ↦ L ∘ A⁻¹` has bounded derivatives on bounded sets of uniformly invertible `A`. -/
theorem sec_inv_bound [FiniteDimensional ℝ G] (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, ∀ (A : E →L[ℝ] F) (L : E →L[ℝ] G), Function.Bijective A →
      ‖A‖ ≤ K → ‖L‖ ≤ K → (∀ v, ‖v‖ ≤ K * ‖A v‖) →
      ∀ k ≤ n, ‖iteratedFDeriv ℝ k (secInv E F G) (A, L)‖ ≤ M := by
  by_cases hd : Module.finrank ℝ E = Module.finrank ℝ F
  swap
  · refine ⟨0, fun A L hA => absurd ?_ hd⟩
    exact (LinearEquiv.ofBijective (A : E →ₗ[ℝ] F) hA).finrank_eq
  obtain ⟨M, hM⟩ := sec_compact_bound (secInv E F G) (secQ E F G K) (secQ_compact E F G K)
    (fun p hp => by
      have hinj : Function.Injective p.1 := (injective_iff_map_eq_zero _).2 fun v hv => by
        have := hp.2 v
        rw [hv, norm_zero, mul_zero] at this
        exact norm_le_zero_iff.1 this
      exact secInv_contDiffAt E F G p.1 p.2 ⟨hinj,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (p.1 : E →ₗ[ℝ] F)) hd).1 hinj⟩) n
  refine ⟨M, fun A L hA hAK hLK hlow => hM (A, L) ?_⟩
  exact ⟨⟨mem_closedBall_zero_iff.2 hAK, mem_closedBall_zero_iff.2 hLK⟩, hlow⟩
end

theorem exists_bound_iteratedFDeriv_of_comp_eq_aux {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (n : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (K : ℝ),
    ∃ M : ℝ, ∀ (P : E → F) (B : E → G) (V : F → G) (x : E), ContDiffAt ℝ n P x →
      ContDiffAt ℝ n B x → ContDiffAt ℝ n V (P x) → (∀ᶠ y in 𝓝 x, V (P y) = B y) →
      Function.Bijective (fderiv ℝ P x) → (∀ v, ‖v‖ ≤ K * ‖fderiv ℝ P x v‖) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k P x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k B x‖ ≤ K) →
      ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k V (P x)‖ ≤ M := by
  induction n with
  | zero => exact fun K => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega⟩
  | succ n ih =>
    intro G _ _ _ K
    obtain ⟨M₁, hM₁⟩ := sec_inv_bound E F G n K
    set K₁ : ℝ := max K 1 with hK₁
    set K₂ : ℝ := max K (∑ k ∈ Finset.range (n + 1), (k ! : ℝ) * |M₁| * K₁ ^ k) with hK₂
    obtain ⟨M₂, hM₂⟩ := ih (G := F →L[ℝ] G) K₂
    refine ⟨max |M₁| M₂, fun P B V x hP hB hV hPB hbij hlow hbd k hk1 hk => ?_⟩
    have hn1 : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hle1 : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hdP : ContDiffAt ℝ n (fderiv ℝ P) x := hP.fderiv_right (by norm_cast)
    have hdB : ContDiffAt ℝ n (fderiv ℝ B) x := hB.fderiv_right (by norm_cast)
    have hdV : ContDiffAt ℝ n (fderiv ℝ V) (P x) := hV.fderiv_right (by norm_cast)
    have hP1 : ‖fderiv ℝ P x‖ ≤ K := by
      have := (hbd 1 le_rfl (by omega)).1; rwa [norm_iteratedFDeriv_one] at this
    have hB1 : ‖fderiv ℝ B x‖ ≤ K := by
      have := (hbd 1 le_rfl (by omega)).2; rwa [norm_iteratedFDeriv_one] at this
    have hgb := hM₁ (fderiv ℝ P x) (fderiv ℝ B x) hbij hP1 hB1 hlow
    have hgs := secInv_contDiffAt E F G (fderiv ℝ P x) (fderiv ℝ B x) hbij
    set B' : E → F →L[ℝ] G := fun y => secInv E F G (fderiv ℝ P y, fderiv ℝ B y) with hB'
    have hbij' : ∀ᶠ y in 𝓝 x, Function.Bijective (fderiv ℝ P y) := by
      have hc : ContinuousAt (fderiv ℝ P) x := hdP.continuousAt
      let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ P x)
        (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
      have he : (e : E →L[ℝ] F) = fderiv ℝ P x := by ext x; rfl
      filter_upwards [hc.preimage_mem_nhds (by rw [← he]; exact ContinuousLinearEquiv.nhds e)]
        with y hy
      obtain ⟨e', he'⟩ := hy
      rw [← he']; exact e'.bijective
    have hVB : ∀ᶠ y in 𝓝 x, fderiv ℝ V (P y) = B' y := by
      have h1 := hP.eventually (by simp)
      have h2 := hP.continuousAt.eventually (hV.eventually (by simp))
      filter_upwards [h1, h2, hPB.eventually_nhds, hbij'] with y hy1 hy2 hy3 hy4
      have h3 : fderiv ℝ B y = (fderiv ℝ V (P y)).comp (fderiv ℝ P y) := by
        rw [← (show (fun y => V (P y)) =ᶠ[𝓝 y] B from hy3).fderiv_eq]
        exact fderiv_comp y (hy2.differentiableAt hn1) (hy1.differentiableAt hn1)
      let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective (fderiv ℝ P y)
        (LinearMap.ker_eq_bot.2 hy4.1) (LinearMap.range_eq_top.2 hy4.2)
      have he : (e : E →L[ℝ] F) = fderiv ℝ P y := by ext x; rfl
      show _ = (fderiv ℝ B y).comp (fderiv ℝ P y).inverse
      rw [h3, ← he, ContinuousLinearMap.inverse_equiv]
      ext v
      simp
    have hB's : ContDiffAt ℝ n B' x :=
      ContDiffAt.comp x (g := secInv E F G) (f := fun y => (fderiv ℝ P y, fderiv ℝ B y))
        (hgs.of_le (by exact_mod_cast le_top)) (hdP.prodMk hdB)
    have hB'b : ∀ j ≤ n, ‖iteratedFDeriv ℝ j B' x‖ ≤ (j ! : ℝ) * |M₁| * K₁ ^ j := by
      intro j hj
      have hjn : (j : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hj
      refine sec_comp_bound (f := secInv E F G) (X := fun y => (fderiv ℝ P y, fderiv ℝ B y))
        (hgs.of_le (by exact_mod_cast le_top)) ((hdP.prodMk hdB).of_le hjn)
        (fun i hi => (hgb i (hi.trans hj)).trans (le_abs_self _)) (fun i hi1 hi => ?_)
      have hin : (i : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hi.trans hj
      have hb := hbd (i + 1) (by omega) (by omega)
      rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv] at hb
      refine (sec_prod_bound (hdP.of_le hin) (hdB.of_le hin) hb.1 hb.2).trans ?_
      exact (le_max_left K 1).trans (le_self_pow₀ (le_max_right _ _) (by omega))
    obtain rfl | hk2 : k = 1 ∨ 2 ≤ k := by omega
    · rw [norm_iteratedFDeriv_one, hVB.self_of_nhds]
      have := hB'b 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero] at this
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one] at this
      exact this.trans (le_max_left _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv]
      refine (hM₂ P B' (fderiv ℝ V) x (hP.of_le (by exact_mod_cast Nat.le_succ n)) hB's hdV hVB
        hbij (fun v => (hlow v).trans ?_) (fun i hi1 hi => ⟨?_, ?_⟩) j (by omega)
        (by omega)).trans (le_max_right _ _)
      · gcongr; exact le_max_left _ _
      · exact (hbd i hi1 (by omega)).1.trans (le_max_left _ _)
      · refine (hB'b i hi).trans (le_trans ?_ (le_max_right _ _))
        exact Finset.single_le_sum (f := fun k => (k ! : ℝ) * |M₁| * K₁ ^ k)
          (fun k _ => by positivity) (Finset.mem_range.2 (by omega))

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff NNReal Nat

theorem sec_local_inv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] (f : E → F) (a : E)
    (hf : ContDiffAt ℝ ∞ f a) (hb : Function.Bijective (fderiv ℝ f a)) :
    ∃ σ : F → E, ContDiffAt ℝ ∞ σ (f a) ∧ σ (f a) = a ∧ (∀ᶠ y in 𝓝 (f a), f (σ y) = y) ∧
      ∀ᶠ x in 𝓝 a, σ (f x) = x := by
  haveI : FiniteDimensional ℝ F :=
    (LinearEquiv.ofBijective (fderiv ℝ f a : E →ₗ[ℝ] F) hb).finiteDimensional
  set L := (LinearEquiv.ofBijective (fderiv ℝ f a : E →ₗ[ℝ] F) hb).toContinuousLinearEquiv
  have hL : HasFDerivAt f (L : E →L[ℝ] F) a := by
    have : (L : E →L[ℝ] F) = fderiv ℝ f a := ContinuousLinearMap.ext fun _ => rfl
    rw [this]; exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt' hL (by simp)
  exact ⟨hf.localInverse hL (by simp), hf.to_localInverse hL (by simp),
    hf.localInverse_apply_image hL (by simp), hs.eventually_right_inverse,
    hs.eventually_left_inverse⟩

/-- uniform inverse function theorem -/
theorem sec_unif_inv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F] {r C : ℝ} (hr : 0 < r) (hC : 1 ≤ C) :
    ∃ s₀ > 0, s₀ < r ∧ ∀ Ψ : E → F, (∀ q ∈ ball (0 : E) r, ContDiffAt ℝ ∞ Ψ q ∧
      ‖iteratedFDeriv ℝ 2 Ψ q‖ ≤ C) → Function.Bijective (fderiv ℝ Ψ 0) →
      (∀ v, ‖v‖ ≤ C * ‖fderiv ℝ Ψ 0 v‖) →
      (∀ q ∈ closedBall (0 : E) s₀, ‖fderiv ℝ Ψ q - fderiv ℝ Ψ 0‖ ≤ C * ‖q‖) ∧
      (∀ p ∈ closedBall (0 : E) s₀, ∀ q ∈ closedBall (0 : E) s₀,
        ‖p - q‖ ≤ 2 * C * ‖Ψ p - Ψ q‖) ∧
      ∀ y, ‖y - Ψ 0‖ ≤ s₀ / (2 * C) → ∃ p ∈ closedBall (0 : E) s₀, Ψ p = y := by
  have hC0 : 0 < C := by linarith
  refine ⟨min (r / 2) (1 / (4 * C ^ 2)), by positivity, (min_le_left _ _).trans_lt (by linarith),
    fun Ψ hΨ hb hinv => ?_⟩
  set s₀ := min (r / 2) (1 / (4 * C ^ 2)) with hs₀
  have hs0 : 0 < s₀ := by rw [hs₀]; positivity
  have hsr : closedBall (0 : E) s₀ ⊆ ball 0 r :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have hsC : C * s₀ ≤ 1 / (4 * C) := by
    calc C * s₀ ≤ C * (1 / (4 * C ^ 2)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
      _ = _ := by field_simp
  have hd1 : ∀ q ∈ closedBall (0 : E) s₀, ‖fderiv ℝ Ψ q - fderiv ℝ Ψ 0‖ ≤ C * ‖q‖ := by
    intro q hq
    have h := (convex_closedBall (0 : E) s₀).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fderiv ℝ Ψ) (C := C) (fun x hx => ((hΨ x (hsr hx)).1.fderiv_right (m := 1)
        (by norm_cast)).differentiableAt (by simp)) (fun x hx => ?_)
        (mem_closedBall_self hs0.le) hq
    · simpa using h
    · rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact (hΨ x (hsr hx)).2
  haveI : FiniteDimensional ℝ F :=
    (LinearEquiv.ofBijective (fderiv ℝ Ψ 0 : E →ₗ[ℝ] F) hb).finiteDimensional
  set L := (LinearEquiv.ofBijective (fderiv ℝ Ψ 0 : E →ₗ[ℝ] F) hb).toContinuousLinearEquiv
  have hL : (L : E →L[ℝ] F) = fderiv ℝ Ψ 0 := ContinuousLinearMap.ext fun _ => rfl
  have happ : ∀ p ∈ closedBall (0 : E) s₀, ∀ q ∈ closedBall (0 : E) s₀,
      ‖Ψ p - Ψ q - fderiv ℝ Ψ 0 (p - q)‖ ≤ 1 / (4 * C) * ‖p - q‖ := by
    intro p hp q hq
    refine (convex_closedBall (0 : E) s₀).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (fun x hx => (hΨ x (hsr hx)).1.differentiableAt (by simp)) (fun x hx => ?_) hq hp
    refine (hd1 x hx).trans (le_trans ?_ hsC)
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hC0.le
  refine ⟨hd1, fun p hp q hq => ?_, fun y hy => ?_⟩
  · have h1 := happ p hp q hq
    have h2 := hinv (p - q)
    have h3 : ‖fderiv ℝ Ψ 0 (p - q)‖ ≤ ‖Ψ p - Ψ q‖ + 1 / (4 * C) * ‖p - q‖ := by
      have := norm_sub_norm_le (fderiv ℝ Ψ 0 (p - q)) (Ψ p - Ψ q)
      rw [norm_sub_rev (fderiv ℝ Ψ 0 (p - q))] at this; linarith
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 hC0.le)
    have h5 : C * (‖Ψ p - Ψ q‖ + 1 / (4 * C) * ‖p - q‖) = C * ‖Ψ p - Ψ q‖ + ‖p - q‖ / 4 := by
      field_simp
    have := norm_nonneg (p - q)
    rw [h5] at h4; nlinarith [norm_nonneg (Ψ p - Ψ q)]
  · have hsn : ‖(L.symm : F →L[ℝ] E)‖ ≤ C := by
      refine ContinuousLinearMap.opNorm_le_bound _ hC0.le fun x => ?_
      have := hinv (L.symm x)
      rwa [← hL, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at this
    have hsn0 : 0 < ‖(L.symm : F →L[ℝ] E)‖ := by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      refine norm_pos_iff.2 fun h => hv ?_
      have := DFunLike.congr_fun h (L v)
      simpa using this
    have hi : C⁻¹ ≤ ‖(L.symm : F →L[ℝ] E)‖⁻¹ := inv_anti₀ hsn0 hsn
    have hc4 : (1 : ℝ) / (4 * C) = C⁻¹ / 4 := by field_simp
    have hCi : 0 < C⁻¹ := by positivity
    obtain ⟨p, hp, h0, -⟩ := exists_zero_of_approximatesLinearOn_closedBall L
      (Real.toNNReal (1 / (4 * C))) (by
        rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
        simp only [NNReal.coe_inv, coe_nnnorm]
        rw [hc4]; linarith) (fun x => Ψ x - y) s₀ hs0.le (by
        intro p hp q hq
        rw [Real.coe_toNNReal _ (by positivity), hL]
        simpa using happ p hp q hq) (by
        rw [Real.coe_toNNReal _ (by positivity), norm_sub_rev]
        refine hy.trans ?_
        simp only [NNReal.coe_inv, coe_nnnorm]
        have : s₀ / (2 * C) = C⁻¹ / 2 * s₀ := by field_simp
        rw [this, hc4]
        exact mul_le_mul_of_nonneg_right (by linarith) hs0.le)
    exact ⟨p, hp, sub_eq_zero.1 h0⟩

theorem sec_iter_sub_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : F) (x : E) {k : ℕ} (hk : 1 ≤ k)
    (hf : ContDiffAt ℝ k f x) :
    iteratedFDeriv ℝ k (fun y => f y - a) x = iteratedFDeriv ℝ k f x := by
  have h := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k) (f := f) (g := fun _ => a) hf
    contDiffAt_const
  have h2 : iteratedFDeriv ℝ k (fun _ : E => a) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (by omega)]; rfl
  rw [h2, sub_zero] at h
  exact h

/-- derivative bounds for the inner factor of a composition -/
theorem sec_inner_bound {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (n : ℕ) (K : ℝ) :
    ∃ M : ℝ, ∀ (Ψ : E → F) (U : D → F) (G : D → E) (x : D), ContDiffAt ℝ ∞ Ψ (G x) →
      ContDiffAt ℝ ∞ U x → ContinuousAt G x → (∀ᶠ y in 𝓝 x, Ψ (G y) = U y) →
      Function.Bijective (fderiv ℝ Ψ (G x)) → (∀ v, ‖v‖ ≤ K * ‖fderiv ℝ Ψ (G x) v‖) →
      (∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k Ψ (G x)‖ ≤ K ∧ ‖iteratedFDeriv ℝ k U x‖ ≤ K) →
      ∀ k, 1 ≤ k → k ≤ n → ‖iteratedFDeriv ℝ k G x‖ ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_of_comp_eq (E := E) (F := F) (G := E) n (max 1 K)
  refine ⟨n ! * max 0 M * max 1 K ^ n, fun Ψ U G x hΨ hU hG hev hb hinv hbd k hk hkn => ?_⟩
  obtain ⟨σ, hσ, hσa, -, hσl⟩ := sec_local_inv Ψ (G x) hΨ hb
  have hfin : ∀ {m : ℕ}, (m : WithTop ℕ∞) ≤ ∞ := fun {m} => by exact_mod_cast le_top
  have hid : ∀ k, 1 ≤ k → ‖iteratedFDeriv ℝ k (id : E → E) (G x)‖ ≤ 1 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv]
    have : fderiv ℝ (id : E → E) = fun _ => ContinuousLinearMap.id ℝ E := by
      funext y; exact fderiv_id
    rw [this]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp
  have hσb := hM Ψ id σ (G x) (hΨ.of_le hfin) contDiffAt_id (hσ.of_le hfin) hσl hb
    (fun v => (hinv v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    fun k h1 h2 => ⟨(hbd k h1 h2).1.trans (le_max_right _ _), (hid k h1).trans (le_max_left _ _)⟩
  have hx : Ψ (G x) = U x := hev.self_of_nhds
  rw [hx] at hσ hσb
  have hGe : G =ᶠ[𝓝 x] fun y => σ (U y) := by
    filter_upwards [hev, hG.eventually hσl] with y h1 h2
    rw [← h1, h2]
  have hGs : ContDiffAt ℝ ∞ G x := (hσ.comp x hU).congr_of_eventuallyEq hGe
  have hGe' : (fun y => G y - G x) =ᶠ[𝓝 x] fun y => (fun u => σ u - G x) (U y) := by
    filter_upwards [hGe] with y h; simp only [h]
  rw [← sec_iter_sub_const G (G x) x hk (hGs.of_le hfin), (Filter.EventuallyEq.iteratedFDeriv ℝ hGe' k).eq_of_nhds]
  have hσ0 : σ (U x) = G x := by rw [← hx, hσa]
  refine (sec_comp_bound (C := max 0 M) (D := max 1 K)
    (f := fun u => σ u - G x) (X := U) ((hσ.sub contDiffAt_const).of_le hfin) (hU.of_le hfin)
    (fun i hi => ?_) fun i h1 h2 => ?_).trans ?_
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [norm_iteratedFDeriv_zero, hσ0, sub_self, norm_zero]; exact le_max_left _ _
    · rw [sec_iter_sub_const σ (G x) _ hi0 (hσ.of_le hfin)]
      exact (hσb i hi0 (hi.trans hkn)).trans (le_max_right _ _)
  · exact ((hbd i h1 (h2.trans hkn)).2.trans (le_max_right _ _)).trans
      (le_self_pow₀ (le_max_left _ _) (by omega))
  · have h1 : ((k ! : ℕ) : ℝ) ≤ (n ! : ℕ) := by exact_mod_cast Nat.factorial_le hkn
    have h2 : max 1 K ^ k ≤ max 1 K ^ n := pow_le_pow_right₀ (le_max_left _ _) hkn
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (le_max_left _ _)) h2 (by positivity)
      (by positivity)

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set MeasureTheory
open scoped ContDiff Real

/-- Mean value inequality on the closed unit disk with finitely many exceptional points. -/
theorem sec_lip_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Γ : Finset ℂ) (d : ℂ → E) (κ : ℝ) (hc : ContinuousOn d (closedBall 0 1))
    (hs : ContDiffOn ℝ 1 d (ball 0 1 \ (Γ : Set ℂ)))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ : Set ℂ), ‖fderiv ℝ d z‖ ≤ κ) :
    ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1, ‖d y - d x‖ ≤ κ * ‖y - x‖ := by
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) := isOpen_ball.sdiff Γ.finite_toSet.isClosed
  have hball : ∀ x ∈ ball (0 : ℂ) 1, ∀ y ∈ ball (0 : ℂ) 1, ‖d y - d x‖ ≤ κ * ‖y - x‖ := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    set γ : ℝ → ℂ := fun t => x + t • (y - x) with hγ
    have hγc : Continuous γ := by fun_prop
    have hγinj : Function.Injective γ := fun s t hst => by
      simp only [hγ, add_right_inj] at hst
      exact smul_left_injective ℝ (sub_ne_zero.2 hxy.symm) hst
    have hγm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht =>
      (convex_ball (0 : ℂ) 1).add_smul_sub_mem hx hy ht
    set S : Set ℝ := γ ⁻¹' (Γ : Set ℂ) with hS
    have hSf : S.Finite := Γ.finite_toSet.preimage hγinj.injOn
    set f' : ℝ → E := fun t => fderiv ℝ d (γ t) (y - x) with hf'
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → HasDerivAt (fun t => d (γ t)) (f' t) t := by
      intro t ht htS
      have h1 : HasDerivAt γ (y - x) t := by
        have h := ((hasDerivAt_id t).smul_const (y - x)).const_add x
        rw [one_smul] at h
        exact h
      have h2 : DifferentiableAt ℝ d (γ t) :=
        (hs.contDiffAt (hO.mem_nhds ⟨hγm t ht, htS⟩)).differentiableAt one_ne_zero
      exact h2.hasFDerivAt.comp_hasDerivAt t h1
    have hbd : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ S → ‖f' t‖ ≤ κ * ‖y - x‖ := fun t ht htS =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hd _ ⟨hγm t ht, htS⟩) (norm_nonneg _))
    have hfc : ContinuousOn f' (Icc 0 1 \ S) := by
      have h1 : ContinuousOn (fderiv ℝ d) (ball (0 : ℂ) 1 \ (Γ : Set ℂ)) :=
        hs.continuousOn_fderiv_of_isOpen hO le_rfl
      exact (h1.comp hγc.continuousOn fun t ht => ⟨hγm t ht.1, ht.2⟩).clm_apply continuousOn_const
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ S := hSf.countable.ae_notMem _
    have hint : IntervalIntegrable f' volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      have hmeas : MeasurableSet (Icc (0 : ℝ) 1 \ S) := measurableSet_Icc.diff hSf.measurableSet
      have hset : (Icc (0 : ℝ) 1 \ S : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) 1 :=
        diff_null_ae_eq_self (hSf.measure_zero _)
      refine IntegrableOn.congr_set_ae ?_ hset.symm
      haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Icc (0 : ℝ) 1 \ S)) :=
        ⟨by rw [Measure.restrict_apply_univ]
            exact (measure_mono diff_subset).trans_lt measure_Icc_lt_top⟩
      exact Integrable.of_bound (hfc.aestronglyMeasurable hmeas) (κ * ‖y - x‖)
        ((ae_restrict_mem hmeas).mono fun t ht => hbd t ht.1 ht.2)
    have hF := integral_eq_of_hasDerivAt_off_countable_of_le (fun t => d (γ t)) f' zero_le_one
      hSf.countable ((hc.mono ball_subset_closedBall).comp hγc.continuousOn hγm)
      (fun t ht => hder t (Ioo_subset_Icc_self ht.1) ht.2) hint
    have h0 : γ 0 = x := by simp [hγ]
    have h1 : γ 1 = y := by simp [hγ]
    simp only [h0, h1] at hF
    rw [← hF]
    have := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := 0) (b := 1) (f := f')
      (C := κ * ‖y - x‖) (by
        filter_upwards [hae] with t ht ht'
        rw [uIoc_of_le zero_le_one] at ht'
        exact hbd t (Ioc_subset_Icc_self ht') ht)
    simpa using this
  intro x hx y hy
  have hlim : ∀ z ∈ closedBall (0 : ℂ) 1, Tendsto (fun s : ℝ => s • z) (𝓝[<] 1)
      (𝓝[closedBall 0 1] z) := fun z hz => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => s • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
        (continuous_id.smul continuous_const).tendsto 1
      rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
      exact mul_le_one₀ hs.2.le (norm_nonneg _) (mem_closedBall_zero_iff.1 hz)
  have hb : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ᶠ s : ℝ in 𝓝[<] 1, s • z ∈ ball (0 : ℂ) 1 := fun z hz => by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs.1.le]
    have := mem_closedBall_zero_iff.1 hz
    nlinarith [hs.1, hs.2, norm_nonneg z]
  have hx' := (hc x hx).tendsto.comp (hlim x hx)
  have hy' := (hc y hy).tendsto.comp (hlim y hy)
  refine le_of_tendsto_of_tendsto (hy'.sub hx').norm
    ((((tendsto_nhds_of_tendsto_nhdsWithin (hlim y hy)).sub
      (tendsto_nhds_of_tendsto_nhdsWithin (hlim x hx))).norm).const_mul κ) ?_
  filter_upwards [hb x hx, hb y hy] with s h1 h2 using hball _ h1 _ h2

/-- A map of the closed unit disk, Lipschitz-close to the identity and preserving the unit circle,
is a bijection of the open disk. -/
theorem sec_disk_bijOn (P : ℂ → ℂ)
    (hL : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖(P y - y) - (P x - x)‖ ≤ 1 / 2 * ‖y - x‖)
    (h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z - z‖ ≤ 1 / 2)
    (hS : ∀ z ∈ sphere (0 : ℂ) 1, P z ∈ sphere (0 : ℂ) 1) :
    BijOn P (ball 0 1) (ball 0 1) ∧ InjOn P (closedBall 0 1) ∧
      SurjOn P (sphere 0 1) (sphere 0 1) := by
  have hlow : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ := fun x hx y hy => by
    have h := hL x hx y hy
    have h2 : y - x = (P y - P x) - ((P y - y) - (P x - x)) := by ring
    have h3 := norm_sub_le (P y - P x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith
  have hup : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
      ‖P y - P x‖ ≤ 2 * ‖y - x‖ := fun x hx y hy => by
    have h := hL x hx y hy
    have h2 : P y - P x = (y - x) + ((P y - y) - (P x - x)) := by ring
    have h3 := norm_add_le (y - x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith [norm_nonneg (y - x)]
  have hinj : InjOn P (closedBall 0 1) := fun x hx y hy hxy => by
    have := hlow x hx y hy
    rw [hxy, sub_self, norm_zero] at this
    have h0 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  have hc : ContinuousOn P (closedBall 0 1) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [dist_eq_norm, dist_eq_norm]
    exact hup y hy x hx
  -- the circle
  have hcirc : SurjOn P (sphere 0 1) (sphere 0 1) := by
    intro y hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    set E : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) with hE
    have hE1 : ∀ θ, ‖E θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I θ
    have hEs : ∀ θ, E θ ∈ sphere (0 : ℂ) 1 := fun θ => mem_sphere_zero_iff_norm.2 (hE1 θ)
    have hEc : Continuous E := by fun_prop
    set q : ℝ → ℂ := fun θ => P (E θ) * Complex.exp (-(θ * Complex.I)) with hq
    have hqE : ∀ θ, q θ * E θ = P (E θ) := fun θ => by
      simp only [hq, hE, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    have hq1 : ∀ θ, ‖q θ‖ = 1 := fun θ => by
      have := congrArg norm (hqE θ)
      rw [norm_mul, hE1, mul_one, mem_sphere_zero_iff_norm.1 (hS _ (hEs θ))] at this
      exact this
    have hqn : ∀ θ, ‖q θ - 1‖ ≤ 1 / 2 := fun θ => by
      have h := h1 _ (sphere_subset_closedBall (hEs θ))
      have h2 : P (E θ) - E θ = (q θ - 1) * E θ := by rw [sub_mul, hqE, one_mul]
      rwa [h2, norm_mul, hE1, mul_one] at h
    have hqc : Continuous q := by
      refine (hc.comp_continuous hEc fun θ => sphere_subset_closedBall (hEs θ)).mul ?_
      fun_prop
    have hqs : ∀ θ, q θ ∈ Complex.slitPlane := fun θ => by
      left
      have h2 := (Complex.abs_re_le_norm (q θ - 1)).trans (hqn θ)
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [(abs_le.1 h2).1]
    set φ : ℝ → ℝ := fun θ => θ + (q θ).arg with hφ
    have hφc : Continuous φ := continuous_id.add
      (continuous_iff_continuousAt.2 fun θ =>
        (Complex.continuousAt_arg (hqs θ)).comp hqc.continuousAt)
    have hmem : y.arg ∈ Icc (φ (y.arg - π)) (φ (y.arg + π)) := by
      constructor
      · have := Complex.arg_le_pi (q (y.arg - π)); simp only [hφ]; linarith
      · have := Complex.neg_pi_lt_arg (q (y.arg + π)); simp only [hφ]; linarith
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc (by linarith [Real.pi_pos]) hφc.continuousOn hmem
    refine ⟨E θ, hEs θ, ?_⟩
    rw [← hqE θ]
    have h3 : q θ = Complex.exp ((q θ).arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I (q θ)
      rw [hq1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have h4 : y = Complex.exp (y.arg * Complex.I) := by
      have := Complex.norm_mul_exp_arg_mul_I y
      rw [hy1, Complex.ofReal_one, one_mul] at this
      exact this.symm
    rw [h3, h4, ← hθ]
    simp only [hE, hφ, ← Complex.exp_add]
    push_cast
    congr 1; ring
  have hbB : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hnot : ∀ x ∈ ball (0 : ℂ) 1, P x ∉ sphere (0 : ℂ) 1 := fun x hx h => by
    obtain ⟨x', hx', hxx⟩ := hcirc h
    have := hinj (sphere_subset_closedBall hx') (hbB hx) hxx
    rw [this] at hx'
    exact (mem_ball_zero_iff.1 hx).ne (mem_sphere_zero_iff_norm.1 hx')
  have hpre : IsPreconnected (P '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (hc.mono hbB)
  have hmaps : MapsTo P (ball 0 1) (ball 0 1) := by
    have h := hpre.subset_or_subset (u := ball 0 1) (v := (closedBall 0 1)ᶜ) isOpen_ball
      isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left hbB) (by
        rintro _ ⟨x, hx, rfl⟩
        have hne : ‖P x‖ ≠ 1 := fun h => hnot x hx (mem_sphere_zero_iff_norm.2 h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl (mem_ball_zero_iff.2 h)
        · exact Or.inr fun hc => absurd (mem_closedBall_zero_iff.1 hc) (not_le.2 h))
    rcases h with h | h
    · exact fun x hx => h (mem_image_of_mem _ hx)
    · exfalso
      refine h (mem_image_of_mem _ (mem_ball_self one_pos)) ?_
      have := h1 0 (mem_closedBall_self zero_le_one)
      rw [sub_zero] at this
      exact mem_closedBall_zero_iff.2 (this.trans (by norm_num))
  refine ⟨⟨hmaps, hinj.mono hbB, ?_⟩, hinj, hcirc⟩
  have happ : ApproximatesLinearOn P ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (ball 0 1) (1 / 2) := fun x hx y hy => by
    have h := hL y (hbB hy) x (hbB hx)
    have h2 : P x - P y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        (P x - x) - (P y - y) := by simp; ring
    rw [h2]
    simpa using h
  have hopen : IsOpen (P '' ball 0 1) := by
    refine happ.open_image (f' := ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ))
      (ContinuousLinearEquiv.refl ℝ ℂ).toNonlinearRightInverse isOpen_ball (Or.inr ?_)
    have h2 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ ≤ 1 := by
      exact_mod_cast ContinuousLinearMap.norm_id_le
    have h3 : (1 : NNReal) ≤ ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
      refine (one_le_inv₀ ?_).2 h2
      have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖ = 1 := by
        exact ContinuousLinearMap.norm_id
      exact_mod_cast this ▸ one_pos
    exact lt_of_lt_of_le (by norm_num) h3
  have hK : IsClosed (P '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed
  have h := (convex_ball (0 : ℂ) 1).isPreconnected.subset_or_subset (u := P '' ball 0 1)
    (v := (P '' closedBall 0 1)ᶜ) hopen hK.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono hbB)) (by
      intro y hy
      by_cases hyK : y ∈ P '' closedBall 0 1
      · obtain ⟨x, hx, rfl⟩ := hyK
        left
        rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
        · exact mem_image_of_mem _ (mem_ball_zero_iff.2 h)
        · exact absurd (mem_sphere_zero_iff_norm.1 (hS x (mem_sphere_zero_iff_norm.2 h)))
            (mem_ball_zero_iff.1 hy).ne
      · exact Or.inr hyK)
  rcases h with h | h
  · exact h
  · exact absurd (mem_image_of_mem P (hbB (mem_ball_self one_pos)))
      (h (hmaps (mem_ball_self one_pos)))

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem sec_iter_scale {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a : E) {l : ℝ} (hl : 0 < l) (k : ℕ)
    (q : E) : ‖iteratedFDeriv ℝ k (fun q => f (a + l • q)) q‖ =
      l ^ k * ‖iteratedFDeriv ℝ k f (a + l • q)‖ := by
  let g : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 l hl.ne')
  have hg : ∀ x, g x = l • x := fun x => rfl
  have h1 : (fun q => f (a + l • q)) = (fun y => f (a + y)) ∘ g := by ext x; simp [hg]
  have h0 := g.iteratedFDerivWithin_comp_right (fun y => f (a + y)) uniqueDiffOn_univ
    (mem_univ (g q)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
    iteratedFDeriv_comp_add_left, hg] at h0
  rw [h1, h0]
  have h2 : (iteratedFDeriv ℝ k f (a + l • q)).compContinuousLinearMap
      (fun _ => (g : E →L[ℝ] E)) = (l ^ k) • iteratedFDeriv ℝ k f (a + l • q) := by
    ext m
    have : (fun i => (g : E →L[ℝ] E) (m i)) = fun i => l • m i := rfl
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, this,
      ContinuousMultilinearMap.smul_apply]
    rw [ContinuousMultilinearMap.map_smul_univ]
    simp
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem sec_cylWeight_pos {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : 0 < cylWeight Γ₀ z :=
  Finset.prod_pos fun w hw => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (h ▸ hw))

theorem sec_cylWeight_continuous (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight; fun_prop

theorem sec_exists_ccwLoop {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) : ∃ t : ℝ, ccwLoop 1 t = ζ := by
  refine ⟨ζ.arg / (2 * π), ?_⟩
  have h1 := Complex.norm_mul_exp_arg_mul_I ζ
  rw [mem_sphere_zero_iff_norm.1 hζ, Complex.ofReal_one, one_mul] at h1
  have h2 : 2 * π * (ζ.arg / (2 * π)) = ζ.arg := by field_simp
  rw [ccwLoop, h2, Complex.ofReal_one, one_mul, h1]

theorem sec_ccwLoop_mem (t : ℝ) : ccwLoop 1 t ∈ sphere (0 : ℂ) 1 := by
  simp [ccwLoop, Complex.norm_exp]

/-- closure of the punctured open disk -/
theorem sec_mem_closure {Γ₀ : Finset ℂ} {x : ℂ} (hx : x ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :
    x ∈ closure (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := by
  have h : x ∈ closure (ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hx.1
  have hO : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have := hO.inter_closure (t := ball (0 : ℂ) 1) ⟨hx.2, h⟩
  rwa [inter_comm, ← diff_eq] at this

/-- a linear map within `1/2` of the identity -/
theorem sec_near_id {L : ℂ →L[ℝ] ℂ} (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2) :
    (∀ v, ‖v‖ ≤ 2 * ‖L v‖) ∧ Function.Bijective L := by
  have h1 : ∀ v, ‖v‖ ≤ 2 * ‖L v‖ := fun v => by
    have h := (L - ContinuousLinearMap.id ℝ ℂ).le_of_opNorm_le hL v
    have h2 : v = L v - (L - ContinuousLinearMap.id ℝ ℂ) v := by simp
    have h3 := norm_sub_le (L v) ((L - ContinuousLinearMap.id ℝ ℂ) v)
    rw [← h2] at h3
    linarith
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
    have := h1 a
    rw [ha, norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  exact ⟨h1, hinj, LinearMap.injective_iff_surjective (f := (L : ℂ →ₗ[ℝ] ℂ)).1 hinj⟩

/-- The extended base map. -/
theorem sec_base (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (pr : ℂ → ℂ) (κ : ℝ)
    (hpr : ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ))) (hκ : κ ≤ 1 / 2)
    (hκw : ∀ z ∈ ball (0 : ℂ) 1, κ * cylWeight Γ₀ z ≤ 1 / 2)
    (hcl : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
      ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ)
    (hS : ∀ t : ℝ, ‖pr (ccwLoop 1 t)‖ = 1) :
    ∃ P : ℂ → ℂ, (∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z) ∧ (∀ z ∈ (Γ₀ : Set ℂ), P z = z) ∧
      (∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ ∧ ‖P y - P x‖ ≤ 2 * ‖y - x‖) ∧
      BijOn P (ball 0 1) (ball 0 1) ∧ InjOn P (closedBall 0 1) ∧
      SurjOn P (sphere 0 1) (sphere 0 1) ∧ MapsTo P (sphere 0 1) (sphere 0 1) := by
  classical
  set P : ℂ → ℂ := fun z => if z ∈ (Γ₀ : Set ℂ) then z else pr z with hP
  have hP1 : ∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z := fun z hz => if_neg hz
  have hP2 : ∀ z ∈ (Γ₀ : Set ℂ), P z = z := fun z hz => if_pos hz
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hPe : ∀ z, z ∉ (Γ₀ : Set ℂ) → P =ᶠ[𝓝 z] pr := fun z hz => by
    filter_upwards [hcompl.mem_nhds hz] with y hy using hP1 y hy
  have hκ0 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), 0 ≤ κ := fun z hz =>
    (norm_nonneg _).trans (hcl z hz).2
  have hdb : ∀ z ∈ ball (0 : ℂ) 1, ‖P z - z‖ ≤ |κ| * cylWeight Γ₀ z := fun z hz => by
    by_cases h : z ∈ (Γ₀ : Set ℂ)
    · rw [hP2 z h, sub_self, norm_zero]
      exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    · rw [hP1 z h]
      exact (hcl z ⟨hz, h⟩).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (sec_cylWeight_pos h).le)
  have hdc : ContinuousOn (fun z => P z - z) (closedBall 0 1) := by
    intro z hz
    by_cases h : z ∈ (Γ₀ : Set ℂ)
    · refine ContinuousAt.continuousWithinAt ?_
      have hw : cylWeight Γ₀ z = 0 := Finset.prod_eq_zero (Finset.mem_coe.1 h) (by simp)
      have h0 : Tendsto (fun x => |κ| * cylWeight Γ₀ x) (𝓝 z) (𝓝 0) := by
        have := (continuous_const.mul (sec_cylWeight_continuous Γ₀)).tendsto
          (f := fun x => |κ| * cylWeight Γ₀ x) z
        simpa [hw] using this
      have h1 : Tendsto (fun x => P x - x) (𝓝 z) (𝓝 0) :=
        squeeze_zero_norm' (by
          filter_upwards [isOpen_ball.mem_nhds (hΓ₀ h)] with x hx using hdb x hx) h0
      show Tendsto (fun x => P x - x) (𝓝 z) (𝓝 (P z - z))
      rw [hP2 z h, sub_self]; exact h1
    · have h1 : ContinuousWithinAt pr (closedBall 0 1) z := by
        have := (hpr.continuousOn z ⟨hz, h⟩)
        refine this.mono_of_mem_nhdsWithin ?_
        rw [diff_eq]
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hcompl.mem_nhds h))
      exact (h1.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds (hPe z h)) (hP1 z h)).sub
        continuousWithinAt_id
  have hds : ContDiffOn ℝ 1 (fun z => P z - z) (ball 0 1 \ (Γ₀ : Set ℂ)) := by
    have h1 : ContDiffOn ℝ 1 (fun z => pr z - z) (ball 0 1 \ (Γ₀ : Set ℂ)) :=
      ((hpr.mono (diff_subset_diff_left ball_subset_closedBall)).of_le
        (by exact_mod_cast le_top)).sub contDiffOn_id
    exact h1.congr fun z hz => by rw [hP1 z hz.2]
  have hdd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖fderiv ℝ (fun z => P z - z) z‖ ≤ 1 / 2 := by
    intro z hz
    have hd : DifferentiableAt ℝ pr z := ((hpr.mono (diff_subset_diff_left
      ball_subset_closedBall)).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have h1 : (fun z => P z - z) =ᶠ[𝓝 z] fun z => pr z - z := by
      filter_upwards [hPe z hz.2] with y hy; rw [hy]
    rw [h1.fderiv_eq, fderiv_fun_sub hd differentiableAt_fun_id, fderiv_fun_id]
    exact (hcl z hz).2.trans hκ
  have hL := sec_lip_finite Γ₀ (fun z => P z - z) (1 / 2) hdc hds hdd
  have h1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖P z - z‖ ≤ 1 / 2 := by
    intro z hz
    refine ContinuousWithinAt.closure_le (s := ball (0 : ℂ) 1)
      (by rw [closure_ball _ one_ne_zero]; exact hz)
      ((hdc z hz).mono ball_subset_closedBall).norm continuousWithinAt_const fun y hy => ?_
    by_cases h : y ∈ (Γ₀ : Set ℂ)
    · rw [hP2 y h, sub_self, norm_zero]; norm_num
    · rw [hP1 y h]; exact (hcl y ⟨hy, h⟩).1.trans (hκw y hy)
  have hsG : ∀ z ∈ sphere (0 : ℂ) 1, z ∉ (Γ₀ : Set ℂ) := fun z hz h =>
    (mem_ball_zero_iff.1 (hΓ₀ h)).ne (mem_sphere_zero_iff_norm.1 hz)
  have hS' : ∀ z ∈ sphere (0 : ℂ) 1, P z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    obtain ⟨t, rfl⟩ := sec_exists_ccwLoop hz
    rw [hP1 _ (hsG _ hz)]
    exact mem_sphere_zero_iff_norm.2 (hS t)
  obtain ⟨h2, h3, h4⟩ := sec_disk_bijOn P hL h1 hS'
  refine ⟨P, hP1, hP2, fun x hx y hy => ?_, h2, h3, h4, hS'⟩
  have h := hL x hx y hy
  constructor
  · have h2 : y - x = (P y - P x) - ((P y - y) - (P x - x)) := by ring
    have h3 := norm_sub_le (P y - P x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith
  · have h2 : P y - P x = (y - x) + ((P y - y) - (P x - x)) := by ring
    have h3 := norm_add_le (y - x) ((P y - y) - (P x - x))
    rw [← h2] at h3
    linarith [norm_nonneg (y - x)]

/-- The section. -/
theorem sec_section (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (pr b P : ℂ → ℂ)
    (hpr : ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hb : ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)))
    (hd : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2)
    (hP1 : ∀ z, z ∉ (Γ₀ : Set ℂ) → P z = pr z) (hP2 : ∀ z ∈ (Γ₀ : Set ℂ), P z = z)
    (hPl : ∀ x ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall (0 : ℂ) 1,
        1 / 2 * ‖y - x‖ ≤ ‖P y - P x‖ ∧ ‖P y - P x‖ ≤ 2 * ‖y - x‖)
    (hPb : BijOn P (ball 0 1) (ball 0 1)) (hPi : InjOn P (closedBall 0 1))
    (hPs : SurjOn P (sphere 0 1) (sphere 0 1)) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ ∧
      ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), P z ∈ closedBall (0 : ℂ) 1 → v (P z) = b z := by
  have hcompl : IsOpen ((Γ₀ : Set ℂ)ᶜ) := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hO : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hsurj : SurjOn P (closedBall 0 1) (closedBall 0 1) := by
    intro y hy
    rcases (mem_closedBall_zero_iff.1 hy).lt_or_eq with h | h
    · obtain ⟨x, hx, rfl⟩ := hPb.2.2 (mem_ball_zero_iff.2 h)
      exact ⟨x, ball_subset_closedBall hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := hPs (mem_sphere_zero_iff_norm.2 h)
      exact ⟨x, sphere_subset_closedBall hx, rfl⟩
  set θ : ℂ → ℂ := Function.invFunOn P (closedBall 0 1) with hθ
  have hθm : ∀ y ∈ closedBall (0 : ℂ) 1, θ y ∈ closedBall (0 : ℂ) 1 := fun y hy =>
    Function.invFunOn_mem (hsurj hy)
  have hθe : ∀ y ∈ closedBall (0 : ℂ) 1, P (θ y) = y := fun y hy =>
    Function.invFunOn_eq (hsurj hy)
  have hθΓ : ∀ y ∈ closedBall (0 : ℂ) 1, y ∉ (Γ₀ : Set ℂ) → θ y ∉ (Γ₀ : Set ℂ) :=
    fun y hy hy' h => by
      have h1 := hθe y hy
      rw [hP2 _ h] at h1
      exact hy' (h1 ▸ h)
  have hθP : ∀ z ∈ closedBall (0 : ℂ) 1, P z ∈ closedBall (0 : ℂ) 1 → θ (P z) = z :=
    fun z hz hz' => hPi (hθm _ hz') hz (hθe _ hz')
  have hθc : ContinuousOn θ (closedBall 0 1) := by
    refine LipschitzOnWith.continuousOn (K := 2) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    have h := (hPl _ (hθm y hy) _ (hθm x hx)).1
    rw [hθe x hx, hθe y hy] at h
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    linarith
  obtain ⟨pe, hpes, hpee⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ pr hpr
  obtain ⟨be, hbes, hbee⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ b hb
  have hsm : ContDiffOn ℝ ∞ (fun y => b (θ y)) (closedBall 0 1 \ (Γ₀ : Set ℂ)) := by
    intro y hy
    set x := θ y with hx
    have hxm : x ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hθm y hy.1, hθΓ y hy.1 hy.2⟩
    have hpx : pe x = y := by rw [hpee hxm, ← hP1 x hxm.2, hθe y hy.1]
    have hps : ContDiffAt ℝ ∞ pe x := hpes.contDiffAt (hcompl.mem_nhds hxm.2)
    have hnear : ‖fderiv ℝ pe x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2 := by
      have hc : ContinuousAt (fderiv ℝ pe) x :=
        (hpes.continuousOn_fderiv_of_isOpen hcompl (by simp)).continuousAt (hcompl.mem_nhds hxm.2)
      refine ContinuousWithinAt.closure_le (sec_mem_closure hxm)
        ((hc.sub continuousAt_const).norm.continuousWithinAt) continuousWithinAt_const
        fun z hz => ?_
      have : pe =ᶠ[𝓝 z] pr := by
        filter_upwards [hO.mem_nhds hz] with q hq
        exact hpee ⟨ball_subset_closedBall hq.1, hq.2⟩
      show ‖fderiv ℝ pe z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1 / 2
      rw [this.fderiv_eq]; exact hd z hz
    have hbij := (sec_near_id hnear).2
    let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofBijective (fderiv ℝ pe x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
    have he : HasFDerivAt pe (e : ℂ →L[ℝ] ℂ) x := by
      have : (e : ℂ →L[ℝ] ℂ) = fderiv ℝ pe x := by ext v; rfl
      rw [this]; exact (hps.differentiableAt (by simp)).hasFDerivAt
    have hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    set L := hps.localInverse he hn with hLdef
    have hLs : ContDiffAt ℝ ∞ L y := hpx ▸ hps.to_localInverse he hn
    have hLy : L y = x := hpx ▸ hps.localInverse_apply_image he hn
    have hLe : ∀ᶠ q in 𝓝 x, L (pe q) = q :=
      (hps.hasStrictFDerivAt' he hn).eventually_left_inverse
    have hbL : ContDiffAt ℝ ∞ (fun q => be (L q)) y :=
      ContDiffAt.comp y (hLy ▸ hbes.contDiffAt (hcompl.mem_nhds hxm.2)) hLs
    refine hbL.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · have ht : Tendsto θ (𝓝[closedBall 0 1 \ (Γ₀ : Set ℂ)] y) (𝓝 x) :=
        ((hθc y hy.1).mono diff_subset).tendsto
      filter_upwards [ht.eventually hLe, self_mem_nhdsWithin] with q hq hqm
      have hqm' : θ q ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := ⟨hθm q hqm.1, hθΓ q hqm.1 hqm.2⟩
      rw [hpee hqm', ← hP1 _ hqm'.2, hθe q hqm.1] at hq
      show b (θ q) = be (L q)
      rw [hq, hbee hqm']
    · show b (θ y) = be (L y)
      rw [hLy, hbee hxm]
  obtain ⟨v, hv, hve⟩ := exists_contDiffOn_compl_eqOn_closedBall_diff Γ₀ hΓ₀ _ hsm
  refine ⟨v, hv, fun z hz hPz => ?_⟩
  have hPzΓ : P z ∉ (Γ₀ : Set ℂ) := fun h => hz.2 (by
    have h1 : P (P z) = P z := hP2 _ h
    have := hPi hPz hz.1 h1
    rwa [this] at h)
  rw [hve ⟨hPz, hPzΓ⟩]
  show b (θ (P z)) = b z
  rw [hθP z hz.1 hPz]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

/-- derivative of the fibre coordinates compared with that of the zero section -/
theorem sec_first {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : E → F) (U u : ℂ → F) (G : ℂ → E)
    (i : ℂ →L[ℝ] E) (hi : ∀ h, ‖i h‖ ≤ ‖h‖) (C a b : ℝ) (hC : 0 ≤ C)
    (hΨ : DifferentiableAt ℝ Ψ (G 0))
    (hΨ0 : DifferentiableAt ℝ Ψ 0) (hG : DifferentiableAt ℝ G 0)
    (hev : (fun h => Ψ (G h)) =ᶠ[𝓝 0] U) (hu : (fun h => Ψ (i h)) =ᶠ[𝓝 0] u)
    (hinv : ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ Ψ (G 0) v‖) (h1 : ‖fderiv ℝ U 0 - fderiv ℝ u 0‖ ≤ a)
    (h2 : ‖fderiv ℝ Ψ (G 0) - fderiv ℝ Ψ 0‖ ≤ b) :
    ‖fderiv ℝ G 0 - i‖ ≤ C * (a + b) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  have hb : 0 ≤ b := (norm_nonneg _).trans h2
  have e1 : fderiv ℝ U 0 = (fderiv ℝ Ψ (G 0)).comp (fderiv ℝ G 0) := by
    rw [← hev.fderiv_eq]; exact fderiv_comp (0 : ℂ) hΨ hG
  have e2 : fderiv ℝ u 0 = (fderiv ℝ Ψ 0).comp i := by
    rw [← hu.fderiv_eq]
    have h0 : DifferentiableAt ℝ Ψ (i 0) := by rw [map_zero]; exact hΨ0
    have := (h0.hasFDerivAt.comp (0 : ℂ) i.hasFDerivAt).fderiv
    rw [map_zero] at this; exact this
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  refine (hinv _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have e3 : fderiv ℝ Ψ (G 0) ((fderiv ℝ G 0 - i) h) = (fderiv ℝ U 0 - fderiv ℝ u 0) h -
      (fderiv ℝ Ψ (G 0) - fderiv ℝ Ψ 0) (i h) := by
    rw [e1, e2]; simp
  rw [e3]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul h2 (hi h) (norm_nonneg _) hb))

/-- Fibre coordinates of a map close to the zero section of a graph chart. -/
theorem exists_fibre_coordinates_of_close_graphChart_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ s₀ > 0, ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      ∃ pr b : ℂ → ℂ, ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖b z‖ < c ∧ Φ (pr z, b z) = U z ∧
          ∀ ζ y : ℂ, ‖ζ - z‖ ≤ s₀ * cylWeight Γ₀ z → ‖y‖ ≤ s₀ → Φ (ζ, y) = U z →
            ζ = pr z ∧ y = b z) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
          ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ ∧
          ‖b z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ * cylWeight Γ₀ z ^ β) ∧
        ∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K' * cylWeight Γ₀ z ∧
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K' := by
  have hfin : ∀ {m : ℕ}, (m : WithTop ℕ∞) ≤ ∞ := fun {m} => by exact_mod_cast le_top
  obtain ⟨r, hr, hrc, hBG⟩ := graphChart_rescaled_bounds_closedBall H hH e ρ Γ₀ u₀ hΓ₀ c Φ hΦ
  obtain ⟨C, hC1, hC⟩ := hBG 3
  obtain ⟨s₀, hs₀, hsr, hLI⟩ := sec_unif_inv (E := ℂ × ℂ) (F := V 1) hr hC1
  obtain ⟨M, hM⟩ := sec_inner_bound (D := ℂ) (E := ℂ × ℂ) (F := V 1) 3 (max C K)
  obtain ⟨hc, R, hR, -, hbij0, hΦ0, -⟩ := id hΦ
  have hC0 : 0 < C := by linarith
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z => cylWeight Γ₀ z ^ β)
    ((sec_cylWeight_continuous Γ₀).continuousOn.rpow_const fun _ _ => Or.inr hβ.le)
  set W' := max 1 W with hW'
  have hW'1 : 1 ≤ W' := le_max_left _ _
  have hwW : ∀ z ∈ closedBall (0 : ℂ) 1, cylWeight Γ₀ z ^ β ≤ W' := fun z hz => by
    have := hW z hz; rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))
  refine ⟨s₀, hs₀, M, fun κ hκ => ?_⟩
  set C₃ : ℝ := C * (1 + C * (2 * C)) + 2 * C with hC₃
  have hC₃0 : 0 < C₃ := by rw [hC₃]; positivity
  set κ₁ : ℝ := min (s₀ / (4 * C * W')) (κ / (C₃ * W')) with hκ₁
  have hκ₁0 : 0 < κ₁ := by rw [hκ₁]; positivity
  have hκa : κ₁ * W' ≤ s₀ / (4 * C) := by
    calc κ₁ * W' ≤ s₀ / (4 * C * W') * W' :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by field_simp
  have hκb : C₃ * (κ₁ * W') ≤ κ := by
    calc C₃ * (κ₁ * W') ≤ C₃ * (κ / (C₃ * W') * W') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hC₃0.le
      _ = _ := by field_simp
  have hκc : C₃ * κ₁ ≤ κ := by
    refine le_trans ?_ hκb
    rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hW'1
  refine ⟨κ₁, hκ₁0, fun U hU hcl hbd => ?_⟩
  set S : Set ℂ := closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hS
  have hOS : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ S := diff_subset_diff_left ball_subset_closedBall
  have hOo : IsOpen (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) :=
    isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hwpos : ∀ z ∈ S, 0 < cylWeight Γ₀ z := fun z hz => sec_cylWeight_pos hz.2
  have hRS : ∀ z ∈ S, z ∈ ball (0 : ℂ) R \ (Γ₀ : Set ℂ) := fun z hz =>
    ⟨closedBall_subset_ball hR hz.1, hz.2⟩
  have hNpos : ∀ z ∈ S, 0 < ‖Φ (z, 0)‖ := fun z hz =>
    norm_pos_iff.2 (hbij0 z (hRS z hz) 0 (mem_ball_self hc)).1
  -- the rescaled chart
  set Ψ : ℂ → ℂ × ℂ → V 1 := fun z p =>
    ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2) with hΨ
  have hΨ0 : ∀ z, Ψ z 0 = ‖Φ (z, 0)‖⁻¹ • Φ (z, 0) := fun z => by simp [hΨ]
  have hfr : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (V 1) := by
    simp [V, Complex.finrank_real_complex]
  have hbijΨ : ∀ z ∈ S, ∀ q ∈ ball (0 : ℂ × ℂ) r, Function.Bijective (fderiv ℝ (Ψ z) q) := by
    intro z hz q hq
    have hi : Function.Injective (fderiv ℝ (Ψ z) q : ℂ × ℂ →ₗ[ℝ] V 1) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have := (hC z hz q hq).2.2.2.2 v
      have hv' : fderiv ℝ (Ψ z) q v = 0 := hv
      rw [show fderiv ℝ (fun p : ℂ × ℂ =>
          ‖Φ (z, 0)‖⁻¹ • Φ (z + (cylWeight Γ₀ z : ℂ) * p.1, p.2)) q v = 0 from hv',
        norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hi⟩
  have hsub : closedBall (0 : ℂ × ℂ) s₀ ⊆ ball 0 r := closedBall_subset_ball hsr
  have h0r : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) r := mem_ball_self hr
  have hLI' := fun z (hz : z ∈ S) => hLI (Ψ z)
    (fun q hq => ⟨(hC z hz q hq).2.2.1, (hC z hz q hq).2.2.2.1 2 (by norm_num)⟩)
    (hbijΨ z hz 0 h0r) (hC z hz 0 h0r).2.2.2.2
  -- closeness on the closed disk
  have hΦcont : ∀ z ∈ S, ContDiffAt ℝ ∞ (fun y => Φ (y, (0 : ℂ))) z := by
    intro z hz
    have h1 := (hC z hz 0 h0r).2.1
    simp only [Prod.fst_zero, mul_zero, add_zero, Prod.snd_zero] at h1
    exact h1.comp (f := fun y : ℂ => (y, (0 : ℂ))) z (contDiffAt_id.prodMk contDiffAt_const)
  have hcl' : ∀ z ∈ S, ‖U z - Φ (z, 0)‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖Φ (z, 0)‖ := by
    intro z hz
    have hc1 := (hΦcont z hz).continuousAt.continuousWithinAt (s := ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ))
    have hc2 : ContinuousWithinAt U (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) z :=
      (hU.continuousOn z hz).mono hOS
    have hc3 : ContinuousWithinAt (fun z => cylWeight Γ₀ z ^ β)
        (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) z :=
      ((sec_cylWeight_continuous Γ₀).continuousAt.rpow_const (Or.inr hβ.le)).continuousWithinAt
    refine ContinuousWithinAt.closure_le (f := fun z => ‖U z - Φ (z, 0)‖)
      (g := fun z => κ₁ * cylWeight Γ₀ z ^ β * ‖Φ (z, 0)‖) (sec_mem_closure hz)
      (hc2.sub hc1).norm ((continuousWithinAt_const.mul hc3).mul hc1.norm) fun y hy => ?_
    have := (hcl y hy).1
    rwa [← hΦ0 y (hOS hy)] at this
  -- pointwise solution
  have hsol : ∀ z ∈ S, ∃ p ∈ closedBall (0 : ℂ × ℂ) s₀, Ψ z p = ‖Φ (z, 0)‖⁻¹ • U z := by
    intro z hz
    refine (hLI' z hz).2.2 _ ?_
    rw [hΨ0, ← smul_sub, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ (hNpos z hz)]
    refine (hcl' z hz).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc κ₁ * cylWeight Γ₀ z ^ β ≤ κ₁ * W' := mul_le_mul_of_nonneg_left (hwW z hz.1) hκ₁0.le
      _ ≤ s₀ / (4 * C) := hκa
      _ ≤ s₀ / (2 * C) := div_le_div_of_nonneg_left hs₀.le (by positivity) (by linarith)
  choose! p hp hpΨ using hsol
  have hpn : ∀ z ∈ S, ‖p z‖ ≤ 2 * C * (κ₁ * cylWeight Γ₀ z ^ β) := by
    intro z hz
    have h1 := (hLI' z hz).2.1 (p z) (hp z hz) 0 (mem_closedBall_self hs₀.le)
    rw [sub_zero, hpΨ z hz, hΨ0, ← smul_sub, norm_smul, norm_inv, norm_norm] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [inv_mul_le_iff₀ (hNpos z hz)]
    linarith [hcl' z hz]
  have hpn2 : ∀ z ∈ S, ‖p z‖ < s₀ := by
    intro z hz
    refine (hpn z hz).trans_lt ?_
    calc 2 * C * (κ₁ * cylWeight Γ₀ z ^ β) ≤ 2 * C * (s₀ / (4 * C)) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (hwW z hz.1) hκ₁0.le).trans hκa)
            (by positivity)
      _ = s₀ / 2 := by field_simp; ring
      _ < s₀ := by linarith
  set pr : ℂ → ℂ := fun z => z + (cylWeight Γ₀ z : ℂ) * (p z).1 with hpr
  set b : ℂ → ℂ := fun z => (p z).2 with hb
  have hsolΦ : ∀ z ∈ S, Φ (pr z, b z) = U z := by
    intro z hz
    have h1 := hpΨ z hz
    exact smul_right_injective _ (inv_ne_zero (hNpos z hz).ne') h1
  have huniq : ∀ z ∈ S, ∀ ζ y : ℂ, ‖ζ - z‖ ≤ s₀ * cylWeight Γ₀ z → ‖y‖ ≤ s₀ →
      Φ (ζ, y) = U z → ζ = pr z ∧ y = b z := by
    intro z hz ζ y h1 h2 h3
    have hw := hwpos z hz
    have hwc : (cylWeight Γ₀ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
    set q : ℂ × ℂ := ((ζ - z) / (cylWeight Γ₀ z : ℂ), y) with hq
    have hzq : z + (cylWeight Γ₀ z : ℂ) * q.1 = ζ := by rw [hq]; field_simp; ring
    have hqs : q ∈ closedBall (0 : ℂ × ℂ) s₀ := by
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      refine max_le ?_ h2
      simp only [hq]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, div_le_iff₀ hw]; exact h1
    have h4 := (hLI' z hz).2.1 q hqs (p z) (hp z hz)
    have h5 : Ψ z q = Ψ z (p z) := by
      rw [hpΨ z hz]; simp only [hΨ]; rw [hzq]; exact congrArg _ h3
    rw [h5, sub_self, norm_zero, mul_zero] at h4
    have h6 : q = p z := sub_eq_zero.1 (norm_le_zero_iff.1 h4)
    refine ⟨?_, ?_⟩
    · rw [hpr]; simp only; rw [← h6, hzq]
    · rw [hb]; simp only; rw [← h6]
  -- smoothness
  have hsmooth : ∀ z ∈ S, ContDiffWithinAt ℝ ∞ (fun z => (pr z, b z)) S z := by
    intro z hz
    have hw := hwpos z hz
    have hpz : p z ∈ ball (0 : ℂ × ℂ) r := hsub (hp z hz)
    have hΦs : ContDiffAt ℝ ∞ Φ (pr z, b z) := (hC z hz _ hpz).2.1
    have hΦb : Function.Bijective (fderiv ℝ Φ (pr z, b z)) := by
      have hi : Function.Injective (fderiv ℝ Φ (pr z, b z) : ℂ × ℂ →ₗ[ℝ] V 1) := by
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        have hv' : fderiv ℝ Φ (pr z, b z) v = 0 := hv
        have hA : HasFDerivAt (fun q : ℂ × ℂ => (z + (cylWeight Γ₀ z : ℂ) * q.1, q.2))
            (((cylWeight Γ₀ z : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
              (ContinuousLinearMap.snd ℝ ℂ ℂ)) (p z) :=
          ((hasFDerivAt_fst.const_mul _).const_add _).prodMk hasFDerivAt_snd
        have h1 := ((hΦs.differentiableAt (by simp)).hasFDerivAt.comp (p z) hA).const_smul
          ‖Φ (z, 0)‖⁻¹
        have h2 := h1.fderiv
        have h3 := (hbijΨ z hz _ hpz).1
        have h4 : fderiv ℝ (Ψ z) (p z) (v.1 / (cylWeight Γ₀ z : ℂ), v.2) = 0 := by
          refine (DFunLike.congr_fun h2 _).trans ?_
          have hwc : (cylWeight Γ₀ z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
          have : (((cylWeight Γ₀ z : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
              (ContinuousLinearMap.snd ℝ ℂ ℂ)) (v.1 / (cylWeight Γ₀ z : ℂ), v.2) = v := by
            ext <;> simp [mul_div_cancel₀ _ hwc]
          rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, this, hv', smul_zero]
        have h5 := h3 (h4.trans (map_zero _).symm)
        have h6 := congrArg Prod.fst h5
        have h7 := congrArg Prod.snd h5
        simp only [Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, Complex.ofReal_eq_zero,
          hw.ne', or_false] at h6 h7
        exact Prod.ext h6 h7
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hi⟩
    obtain ⟨σ, hσ, hσa, hσr, -⟩ := sec_local_inv Φ (pr z, b z) hΦs hΦb
    rw [hsolΦ z hz] at hσ hσa hσr
    have hUz := hU z hz
    have hcomp : ContDiffWithinAt ℝ ∞ (fun y => σ (U y)) S z := hσ.comp_contDiffWithinAt z hUz
    have hct := hcomp.continuousWithinAt
    have hlim1 : ‖pr z - z‖ < s₀ * cylWeight Γ₀ z := by
      rw [hpr]; simp only
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, mul_comm]
      exact mul_lt_mul_of_pos_right ((norm_fst_le _).trans_lt (hpn2 z hz)) hw
    have hlim2 : ‖b z‖ < s₀ := (norm_snd_le _).trans_lt (hpn2 z hz)
    have hev : (fun z => (pr z, b z)) =ᶠ[𝓝[S] z] fun y => σ (U y) := by
      have e1 : ∀ᶠ y in 𝓝[S] z, ‖(σ (U y)).1 - y‖ < s₀ * cylWeight Γ₀ y := by
        refine (hct.fst.sub continuousWithinAt_id).norm.eventually_lt
          (continuousWithinAt_const.mul (sec_cylWeight_continuous Γ₀).continuousWithinAt) ?_
        show ‖(σ (U z)).1 - z‖ < _
        rw [hσa]; exact hlim1
      have e2 : ∀ᶠ y in 𝓝[S] z, ‖(σ (U y)).2‖ < s₀ := by
        refine hct.snd.norm.eventually_lt continuousWithinAt_const ?_
        show ‖(σ (U z)).2‖ < _
        rw [hσa]; exact hlim2
      filter_upwards [e1, e2, hUz.continuousWithinAt.eventually hσr, self_mem_nhdsWithin]
        with y h1 h2 h3 h4
      have := huniq y h4 (σ (U y)).1 (σ (U y)).2 h1.le h2.le h3
      exact Prod.ext this.1.symm this.2.symm
    exact hcomp.congr_of_eventuallyEq hev hσa.symm
  have hprs : ContDiffOn ℝ ∞ pr S := fun z hz => (hsmooth z hz).fst
  have hbs : ContDiffOn ℝ ∞ b S := fun z hz => (hsmooth z hz).snd
  -- rescaled data at an interior point
  have hmain : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      (‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤
          C * (κ₁ * cylWeight Γ₀ z ^ β + C * ‖p z‖) ∧
        cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ C * (κ₁ * cylWeight Γ₀ z ^ β + C * ‖p z‖)) ∧
      ∀ k, 1 ≤ k → k ≤ 3 → cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ M * cylWeight Γ₀ z ∧
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ M := by
    intro z hz
    have hzS := hOS hz
    have hw := hwpos z hzS
    set w := cylWeight Γ₀ z with hwd
    have hN := hNpos z hzS
    have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw.ne'
    have hSn : S ∈ 𝓝 z := mem_of_superset (hOo.mem_nhds hz) hOS
    have hprz : ContDiffAt ℝ ∞ pr z := (hprs z hzS).contDiffAt hSn
    have hbz : ContDiffAt ℝ ∞ b z := (hbs z hzS).contDiffAt hSn
    have hUz : ContDiffAt ℝ ∞ U z := (hU z hzS).contDiffAt hSn
    set A : ℂ → ℂ := fun h => z + w • h with hA
    have hA0 : A 0 = z := by simp [hA]
    have hAs : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul w)
    have hAd : HasFDerivAt A (w • ContinuousLinearMap.id ℝ ℂ) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_smul w).const_add z
    have hAev : ∀ᶠ h in 𝓝 (0 : ℂ), A h ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) :=
      hAs.continuous.continuousAt.eventually_mem (by rw [hA0]; exact hOo.mem_nhds hz)
    set G : ℂ → ℂ × ℂ := fun h => (w⁻¹ • (pr (A h) - z), b (A h)) with hG
    set Û : ℂ → V 1 := fun h => ‖Φ (z, 0)‖⁻¹ • U (A h) with hÛ
    have hG0 : G 0 = p z := by
      simp only [hG, hA0]
      refine Prod.ext ?_ rfl
      simp only [hpr, add_sub_cancel_left]
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel_left₀ hwc]
    have hprA : ContDiffAt ℝ ∞ (fun h => pr (A h)) 0 :=
      ContDiffAt.comp (g := pr) (f := A) (0 : ℂ) (by rw [hA0]; exact hprz) hAs.contDiffAt
    have hbA : ContDiffAt ℝ ∞ (fun h => b (A h)) 0 :=
      ContDiffAt.comp (g := b) (f := A) (0 : ℂ) (by rw [hA0]; exact hbz) hAs.contDiffAt
    have hUA : ContDiffAt ℝ ∞ (fun h => U (A h)) 0 :=
      ContDiffAt.comp (g := U) (f := A) (0 : ℂ) (by rw [hA0]; exact hUz) hAs.contDiffAt
    have hGs : ContDiffAt ℝ ∞ G 0 := ((hprA.sub contDiffAt_const).const_smul _).prodMk hbA
    have hÛs : ContDiffAt ℝ ∞ Û 0 := hUA.const_smul _
    have hpz : p z ∈ ball (0 : ℂ × ℂ) r := hsub (hp z hzS)
    obtain ⟨-, -, hΨs, hΨb, hΨi⟩ := hC z hzS (p z) hpz
    have hev : ∀ᶠ h in 𝓝 (0 : ℂ), Ψ z (G h) = Û h := by
      filter_upwards [hAev] with h hh
      simp only [hΨ, hG, hÛ]
      have : z + (w : ℂ) * (w⁻¹ • (pr (A h) - z)) = pr (A h) := by
        rw [Complex.real_smul, Complex.ofReal_inv, mul_inv_cancel_left₀ hwc]; ring
      rw [this, hsolΦ _ (hOS hh)]
    have hΦu : Φ (z, 0) = u₀ z := hΦ0 z hzS
    constructor
    · -- first derivatives
      set i : ℂ →L[ℝ] ℂ × ℂ := ContinuousLinearMap.inl ℝ ℂ ℂ with hi
      have hin : ∀ h, ‖i h‖ ≤ ‖h‖ := fun h => by simp [hi, Prod.norm_def]
      have hu0d : DifferentiableAt ℝ u₀ z := by
        have h1 : u₀ =ᶠ[𝓝 z] fun y => Φ (y, 0) := by
          filter_upwards [hOo.mem_nhds hz] with y hy using (hΦ0 y (hOS hy)).symm
        exact ((hΦcont z hzS).differentiableAt (by simp)).congr_of_eventuallyEq h1
      have hdU : HasFDerivAt Û (‖Φ (z, 0)‖⁻¹ •
          (fderiv ℝ U z).comp (w • ContinuousLinearMap.id ℝ ℂ)) 0 := by
        have h1 : HasFDerivAt U (fderiv ℝ U z) (A 0) := by
          rw [hA0]; exact (hUz.differentiableAt (by simp)).hasFDerivAt
        exact (h1.comp (0 : ℂ) hAd).const_smul (‖Φ (z, 0)‖⁻¹)
      have hdu : HasFDerivAt (fun h => ‖Φ (z, 0)‖⁻¹ • u₀ (A h)) (‖Φ (z, 0)‖⁻¹ •
          (fderiv ℝ u₀ z).comp (w • ContinuousLinearMap.id ℝ ℂ)) 0 := by
        have h1 : HasFDerivAt u₀ (fderiv ℝ u₀ z) (A 0) := by
          rw [hA0]; exact hu0d.hasFDerivAt
        exact (h1.comp (0 : ℂ) hAd).const_smul (‖Φ (z, 0)‖⁻¹)
      have hbase : (fun h => Ψ z (i h)) =ᶠ[𝓝 0] fun h => ‖Φ (z, 0)‖⁻¹ • u₀ (A h) := by
        filter_upwards [hAev] with h hh
        rw [← hΦ0 _ (hOS hh)]
        simp [hΨ, hi, hA, hwd, Complex.real_smul]
      have hdd : ‖fderiv ℝ Û 0 - fderiv ℝ (fun h => ‖Φ (z, 0)‖⁻¹ • u₀ (A h)) 0‖ ≤
          κ₁ * w ^ β := by
        rw [hdU.fderiv, hdu.fderiv]
        have e1 : ‖Φ (z, 0)‖⁻¹ • (fderiv ℝ U z).comp (w • ContinuousLinearMap.id ℝ ℂ) -
            ‖Φ (z, 0)‖⁻¹ • (fderiv ℝ u₀ z).comp (w • ContinuousLinearMap.id ℝ ℂ) =
            (‖Φ (z, 0)‖⁻¹ * w) • (fderiv ℝ U z - fderiv ℝ u₀ z) := by
          ext1 v
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_smul,
            smul_sub]
        rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc,
          inv_mul_le_iff₀ hN]
        have := (hcl z hz).2
        rw [← hΦu] at this; linarith
      have hmain := sec_first (Ψ z) Û (fun h => ‖Φ (z, 0)‖⁻¹ • u₀ (A h)) G i hin C (κ₁ * w ^ β)
        (C * ‖p z‖) hC0.le (by rw [hG0]; exact hΨs.differentiableAt (by simp))
        ((hC z hzS 0 h0r).2.2.1.differentiableAt (by simp)) (hGs.differentiableAt (by simp))
        hev hbase (by rw [hG0]; exact hΨi) hdd
        (by rw [hG0]; exact (hLI' z hzS).1 (p z) (hp z hzS))
      have hdG : HasFDerivAt G ((w⁻¹ • (fderiv ℝ pr z).comp (w • ContinuousLinearMap.id ℝ ℂ)).prod
          ((fderiv ℝ b z).comp (w • ContinuousLinearMap.id ℝ ℂ))) 0 := by
        have h1 : HasFDerivAt pr (fderiv ℝ pr z) (A 0) := by
          rw [hA0]; exact (hprz.differentiableAt (by simp)).hasFDerivAt
        have h2 : HasFDerivAt b (fderiv ℝ b z) (A 0) := by
          rw [hA0]; exact (hbz.differentiableAt (by simp)).hasFDerivAt
        exact (((h1.comp (0 : ℂ) hAd).sub_const z).const_smul w⁻¹).prodMk (h2.comp (0 : ℂ) hAd)
      rw [hdG.fderiv] at hmain
      set T := C * (κ₁ * w ^ β + C * ‖p z‖) with hT
      have hT0 : 0 ≤ T := (norm_nonneg _).trans hmain
      have hptw : ∀ v : ℂ, ‖((fderiv ℝ pr z v - v, w • fderiv ℝ b z v) : ℂ × ℂ)‖ ≤ T * ‖v‖ := by
        intro v
        refine le_trans (le_of_eq ?_) ((ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right hmain (norm_nonneg _)))
        congr 1
        refine Prod.ext ?_ ?_
        · simp [hi, smul_smul, inv_mul_cancel₀ hw.ne', -Complex.real_smul]
        · simp [hi, -Complex.real_smul]
      constructor
      · exact ContinuousLinearMap.opNorm_le_bound _ hT0 fun v =>
          (norm_fst_le ((fderiv ℝ pr z v - v, w • fderiv ℝ b z v) : ℂ × ℂ)).trans (hptw v)
      · have : ‖w • fderiv ℝ b z‖ ≤ T := ContinuousLinearMap.opNorm_le_bound _ hT0 fun v =>
          (norm_snd_le ((fderiv ℝ pr z v - v, w • fderiv ℝ b z v) : ℂ × ℂ)).trans (hptw v)
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hw] at this
    · -- higher derivatives
      have hÛb : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k Û 0‖ ≤ K := by
        intro k hk
        have e1 : iteratedFDeriv ℝ k Û 0 =
            ‖Φ (z, 0)‖⁻¹ • iteratedFDeriv ℝ k (fun h => U (A h)) 0 :=
          iteratedFDeriv_const_smul_apply (a := ‖Φ (z, 0)‖⁻¹) (hUA.of_le hfin)
        have e2 := sec_iter_scale U z hw k 0
        rw [smul_zero, add_zero] at e2
        rw [e1, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hN]
        rw [show ‖iteratedFDeriv ℝ k (fun h => U (A h)) 0‖ = _ from e2, hΦu, mul_comm ‖u₀ z‖]
        exact hbd k hk z hz
      have hΨi' : ∀ v, ‖v‖ ≤ max C K * ‖fderiv ℝ (Ψ z) (p z) v‖ := fun v =>
        le_trans (hΨi v) (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      have hGb := hM (Ψ z) Û G 0 (by rw [hG0]; exact hΨs) hÛs hGs.continuousAt hev
        (by rw [hG0]; exact hbijΨ z hzS _ hpz)
        (by rw [hG0]; exact hΨi')
        fun k h1 h2 => ⟨by rw [hG0]; exact (hΨb k h2).trans (le_max_left _ _),
          (hÛb k h2).trans (le_max_right _ _)⟩
      intro k h1 h2
      have hk := hGb k h1 h2
      have hM0 : 0 ≤ M := (norm_nonneg _).trans hk
      constructor
      · have e2 := sec_iter_scale pr z hw k 0
        rw [smul_zero, add_zero] at e2
        rw [← e2]
        have e3 : (fun h => pr (z + w • h) - z) = (w • ContinuousLinearMap.fst ℝ ℂ ℂ) ∘ G := by
          funext h
          simp only [Function.comp_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_fst', hG, hA]
          rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]
        rw [← sec_iter_sub_const (fun h => pr (z + w • h)) z 0 h1 (hprA.of_le hfin), e3,
          ContinuousLinearMap.iteratedFDeriv_comp_left _ hGs hfin]
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
        calc w * ‖ContinuousLinearMap.fst ℝ ℂ ℂ‖ * ‖iteratedFDeriv ℝ k G 0‖ ≤ w * 1 * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ℝ ℂ ℂ) hw.le)
                hk (norm_nonneg _) (by positivity)
          _ = M * w := by ring
      · have e2 := sec_iter_scale b z hw k 0
        rw [smul_zero, add_zero] at e2
        rw [← e2]
        have e3 : (fun h => b (z + w • h)) = (ContinuousLinearMap.snd ℝ ℂ ℂ) ∘ G := by
          funext h; rfl
        rw [e3, ContinuousLinearMap.iteratedFDeriv_comp_left _ hGs hfin]
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        calc ‖ContinuousLinearMap.snd ℝ ℂ ℂ‖ * ‖iteratedFDeriv ℝ k G 0‖ ≤ 1 * M :=
              mul_le_mul (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ) hk (norm_nonneg _) zero_le_one
          _ = M := one_mul _
  refine ⟨pr, b, hprs, hbs, fun z hz => ⟨?_, hsolΦ z hz, huniq z hz⟩, fun z hz => ?_,
    fun k h1 h2 z hz => (hmain z hz).2 k h1 h2⟩
  · exact (((norm_snd_le _).trans_lt (hpn2 z hz)).trans hsr).trans_le hrc
  · have hzS := hOS hz
    have hw := hwpos z hzS
    have hwβ : 0 < cylWeight Γ₀ z ^ β := Real.rpow_pos_of_pos hw β
    obtain ⟨⟨h1, h2⟩, -⟩ := hmain z hz
    have hT : C * (κ₁ * cylWeight Γ₀ z ^ β + C * ‖p z‖) ≤ C₃ * κ₁ * cylWeight Γ₀ z ^ β := by
      have h3 := mul_le_mul_of_nonneg_left (hpn z hzS) hC0.le
      have h4 : 0 ≤ 2 * C * (κ₁ * cylWeight Γ₀ z ^ β) := by positivity
      calc _ ≤ C * (κ₁ * cylWeight Γ₀ z ^ β + C * (2 * C * (κ₁ * cylWeight Γ₀ z ^ β))) :=
            mul_le_mul_of_nonneg_left (by linarith) hC0.le
        _ ≤ C * (κ₁ * cylWeight Γ₀ z ^ β + C * (2 * C * (κ₁ * cylWeight Γ₀ z ^ β))) +
            2 * C * (κ₁ * cylWeight Γ₀ z ^ β) := by linarith
        _ = _ := by rw [hC₃]; ring
    have hP : ‖p z‖ ≤ C₃ * κ₁ * cylWeight Γ₀ z ^ β := by
      refine (hpn z hzS).trans ?_
      have h4 : 0 ≤ C * (1 + C * (2 * C)) * (κ₁ * cylWeight Γ₀ z ^ β) := by positivity
      have : C₃ * κ₁ * cylWeight Γ₀ z ^ β = C * (1 + C * (2 * C)) * (κ₁ * cylWeight Γ₀ z ^ β) +
        2 * C * (κ₁ * cylWeight Γ₀ z ^ β) := by rw [hC₃]; ring
      linarith
    have hsm1 : C₃ * κ₁ * cylWeight Γ₀ z ^ β ≤ κ * cylWeight Γ₀ z ^ β :=
      mul_le_mul_of_nonneg_right hκc hwβ.le
    have hsm2 : C₃ * κ₁ * cylWeight Γ₀ z ^ β ≤ κ := by
      refine le_trans ?_ hκb
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hwW z hzS.1) (by positivity)
    refine ⟨?_, h1.trans (hT.trans hsm2), (norm_snd_le _).trans (hP.trans hsm1),
      h2.trans (hT.trans hsm1)⟩
    rw [hpr]; simp only
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans (hP.trans hsm2)) hw.le

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ)
    (Γ₀ : Finset ℂ) (hΓ₀ : (Γ₀ : Set ℂ) ⊆ ball 0 1) (u₀ : ℂ → V 1)
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (β : ℝ) (hβ : 0 < β) (K : ℝ) :
    ∃ s₀ > 0, ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ U : ℂ → V 1,
      ContDiffOn ℝ ∞ U (closedBall 0 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        ‖U z - u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖ ∧
        cylWeight Γ₀ z * ‖fderiv ℝ U z - fderiv ℝ u₀ z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β * ‖u₀ z‖) →
      (∀ k ≤ 3, ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k U z‖ ≤ K * ‖u₀ z‖) →
      ∃ pr b : ℂ → ℂ, ContDiffOn ℝ ∞ pr (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        ContDiffOn ℝ ∞ b (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖b z‖ < c ∧ Φ (pr z, b z) = U z ∧
          ∀ ζ y : ℂ, ‖ζ - z‖ ≤ s₀ * cylWeight Γ₀ z → ‖y‖ ≤ s₀ → Φ (ζ, y) = U z →
            ζ = pr z ∧ y = b z) ∧
        (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖pr z - z‖ ≤ κ * cylWeight Γ₀ z ∧
          ‖fderiv ℝ pr z - ContinuousLinearMap.id ℝ ℂ‖ ≤ κ ∧
          ‖b z‖ ≤ κ * cylWeight Γ₀ z ^ β ∧
          cylWeight Γ₀ z * ‖fderiv ℝ b z‖ ≤ κ * cylWeight Γ₀ z ^ β) ∧
        ∀ k, 1 ≤ k → k ≤ 3 → ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k pr z‖ ≤ K' * cylWeight Γ₀ z ∧
          cylWeight Γ₀ z ^ k * ‖iteratedFDeriv ℝ k b z‖ ≤ K' :=
  exists_fibre_coordinates_of_close_graphChart_aux H hH e ρ Γ₀ hΓ₀ u₀ c Φ hΦ β hβ K
