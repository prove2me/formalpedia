-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_inter_open
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T10:31:19.199585+00:00
-- url     : https://prove2.me/submissions/61b435f5-ad31-4d8c-9cdb-67b6d938d64e

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence
import Theorems.hex_a5.hex_80.Thm_FiniteEnergyPlane_exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Bases



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem gbb1_ext
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (U : Set X) (hU : IsOpen U)
    (f : ℕ → X → Y) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) (s ∩ U))
    (hb : ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v (s ∩ U) ∧
      ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K := by
  classical
  have hsu : UniqueDiffOn ℝ s := uniqueDiffOn_convex hs hs'
  rcases (s ∩ U).eq_empty_or_nonempty with hE | hNE
  · refine ⟨id, strictMono_id, 0, by rw [hE]; exact contDiffOn_empty, fun K hK _ m => ?_⟩
    rw [subset_eq_empty hK hE]
    exact tendstoUniformlyOn_empty
  -- radii
  have hδ : ∀ x : ↥(s ∩ U), ∃ δ > 0, closedBall (x : X) (2 * δ) ⊆ U := fun x => by
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x x.2.2
    exact ⟨ε / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hεU⟩
  choose δ hδpos hδU using hδ
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : ↥(s ∩ U) => ball (x : X) (δ x)) (fun _ => isOpen_ball)
  have hcov0 : ∀ x ∈ s ∩ U, ∃ i ∈ T, x ∈ ball (i : X) (δ i) := by
    intro x hx
    have : x ∈ ⋃ i ∈ T, ball (i : X) (δ i) := by
      rw [hTU]; exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hδpos _)⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi, hxi⟩
  have hTne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hNE
    obtain ⟨i, hi, -⟩ := hcov0 x hx
    exact ⟨i, hi⟩
  obtain ⟨q, hq⟩ := hTc.exists_eq_range hTne
  set p : ℕ → X := fun i => (q i : X) with hp
  set d : ℕ → ℝ := fun i => δ (q i) with hd
  have hdpos : ∀ i, 0 < d i := fun i => hδpos _
  have hcover : ∀ x ∈ s ∩ U, ∃ i, x ∈ ball (p i) (d i) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := hcov0 x hx
    rw [hq] at hi
    obtain ⟨n, rfl⟩ := hi
    exact ⟨n, hxi⟩
  -- the pieces
  set S : ℕ → Set X := fun i => s ∩ closedBall (p i) (2 * d i) with hS
  have hSsub : ∀ i, S i ⊆ s ∩ U := fun i x hx => ⟨hx.1, hδU _ hx.2⟩
  have hpS : ∀ i, p i ∈ s := fun i => (q i).2.1
  have hSconv : ∀ i, Convex ℝ (S i) := fun i => hs.inter (convex_closedBall _ _)
  have hSint : ∀ i, (interior (S i)).Nonempty := by
    intro i
    obtain ⟨y, hy⟩ := hs'
    set t : ℝ := min 1 (d i / (‖y - p i‖ + 1)) with ht
    have htpos : 0 < t := lt_min one_pos (div_pos (hdpos i) (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hmem := hs.add_smul_sub_mem_interior (hpS i) hy ⟨htpos, ht1⟩
    refine ⟨p i + t • (y - p i), ?_⟩
    rw [hS, interior_inter]
    refine ⟨hmem, ball_subset_interior_closedBall ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
    have h2 : t * ‖y - p i‖ ≤ d i / (‖y - p i‖ + 1) * ‖y - p i‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    have h3 : d i / (‖y - p i‖ + 1) * ‖y - p i‖ < d i := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [hdpos i, norm_nonneg (y - p i)]
    linarith [hdpos i]
  have hSu : ∀ i, UniqueDiffOn ℝ (S i) := fun i => uniqueDiffOn_convex (hSconv i) (hSint i)
  have hsUu : UniqueDiffOn ℝ (s ∩ U) := hsu.inter hU
  -- derivatives within a piece
  have hwS : ∀ i ν m, ∀ x ∈ S i,
      iteratedFDerivWithin ℝ m (f ν) (S i) x = iteratedFDerivWithin ℝ m (f ν) s x := by
    intro i ν m x hx
    rw [iteratedFDerivWithin_subset (hSsub i) (hSu i) hsUu ((hf ν).of_le (by exact_mod_cast le_top)) hx,
      iteratedFDerivWithin_inter_open hU (hSsub i hx).2]
  have hwb : ∀ i (g : X → Y) (m : ℕ), ∀ x ∈ ball (p i) (2 * d i),
      iteratedFDerivWithin ℝ m g (S i) x = iteratedFDerivWithin ℝ m g s x := by
    intro i g m x hx
    rw [← iteratedFDerivWithin_inter_open isOpen_ball hx,
      ← iteratedFDerivWithin_inter_open (s := s) isOpen_ball hx]
    congr 1
    rw [hS, inter_assoc, inter_eq_right.2 ball_subset_closedBall]
  -- one extraction step
  have hstep : ∀ (i : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ w : X → Y, ContDiffOn ℝ ∞ w (S i) ∧ ∀ K ⊆ S i, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (ψ (θ ν))) (S i))
          (iteratedFDerivWithin ℝ m w (S i)) atTop K := by
    intro i ψ hψ
    exact exists_subseq_tendstoUniformlyOn_iteratedFDerivWithin_of_exhaustion (hSconv i)
      (hSint i) (fun ν => f (ψ ν)) (fun ν => (ν : ℝ)) tendsto_natCast_atTop_atTop
      (fun ν => (hf (ψ ν)).mono fun x hx => hSsub i hx.1)
      (fun K hK hKc m => by
        obtain ⟨M, hM⟩ := hb K (hK.trans (hSsub i)) hKc m
        refine ⟨M, (hψ.tendsto_atTop.eventually hM).mono fun ν hν x hx => ?_⟩
        rw [hwS i (ψ ν) m x (hK hx)]
        exact hν x hx)
  choose θ hθ w hw hconv using hstep
  -- the nested subsequences
  let Ψ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun n =>
    Nat.rec ⟨id, strictMono_id⟩ (fun i ψ => ⟨ψ.1 ∘ θ i ψ.1 ψ.2, ψ.2.comp (hθ i ψ.1 ψ.2)⟩) n
  have hΨsucc : ∀ i, (Ψ (i + 1)).1 = (Ψ i).1 ∘ θ i (Ψ i).1 (Ψ i).2 := fun i => rfl
  have hnest : ∀ i n, i ≤ n → ∃ Θ : ℕ → ℕ, StrictMono Θ ∧ (Ψ n).1 = (Ψ i).1 ∘ Θ := by
    intro i n hin
    induction n, hin using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n _ ih =>
      obtain ⟨Θ, hΘ, hΘe⟩ := ih
      refine ⟨Θ ∘ θ n (Ψ n).1 (Ψ n).2, hΘ.comp (hθ _ _ _), ?_⟩
      rw [hΨsucc]
      funext k
      exact congrFun hΘe _
  set φ : ℕ → ℕ := fun n => (Ψ (n + 1)).1 n with hφdef
  have hφ : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    show (Ψ (n + 1)).1 n < (Ψ (n + 1 + 1)).1 (n + 1)
    rw [hΨsucc (n + 1), Function.comp_apply]
    exact (Ψ (n + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((hθ _ _ _).id_le _))
  have hdiag : ∀ i (Q : ℕ → Prop), (∀ᶠ k in atTop, Q ((Ψ (i + 1)).1 k)) →
      ∀ᶠ n in atTop, Q (φ n) := by
    intro i Q hQ
    obtain ⟨N, hN⟩ := eventually_atTop.1 hQ
    refine eventually_atTop.2 ⟨max N i, fun n hn => ?_⟩
    obtain ⟨Θ, hΘ, hΘe⟩ := hnest (i + 1) (n + 1) (by omega)
    show Q ((Ψ (n + 1)).1 n)
    rw [hΘe, Function.comp_apply]
    exact hN _ (le_trans (le_of_max_le_left hn) (hΘ.id_le n))
  -- limits on the pieces
  set W : ℕ → X → Y := fun i => w i (Ψ i).1 (Ψ i).2 with hW
  have hWs : ∀ i, ContDiffOn ℝ ∞ (W i) (S i) := fun i => hw _ _ _
  have hcW : ∀ i, ∀ K ⊆ S i, IsCompact K → ∀ m : ℕ,
      TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ m (f (φ n)) (S i))
        (iteratedFDerivWithin ℝ m (W i) (S i)) atTop K := by
    intro i K hK hKc m
    have h := hconv i (Ψ i).1 (Ψ i).2 K hK hKc m
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    exact hdiag i (fun k => ∀ x ∈ K, dist (iteratedFDerivWithin ℝ m (W i) (S i) x)
      (iteratedFDerivWithin ℝ m (f k) (S i) x) < ε) (h ε hε)
  have hptW : ∀ i, ∀ y ∈ S i, Tendsto (fun n => f (φ n) y) atTop (𝓝 (W i y)) := by
    intro i y hy
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hcW i {y} (singleton_subset_iff.2 hy) isCompact_singleton 0) ε hε] with k hk
    have h := hk y (mem_singleton y)
    rwa [dist_iteratedFDerivWithin_zero, dist_comm] at h
  -- the global limit
  have hballS : ∀ i, ∀ x ∈ s, x ∈ ball (p i) (d i) → x ∈ S i := fun i x hxs hx =>
    ⟨hxs, closedBall_subset_closedBall (by linarith [hdpos i]) (ball_subset_closedBall hx)⟩
  let j : X → ℕ := fun x => if h : x ∈ s ∩ U then Classical.choose (hcover x h) else 0
  have hj : ∀ x ∈ s ∩ U, x ∈ ball (p (j x)) (d (j x)) := by
    intro x hx
    simp only [j, dif_pos hx]
    exact Classical.choose_spec (hcover x hx)
  set v : X → Y := fun x => W (j x) x with hv
  have hvW : ∀ i, ∀ y ∈ S i, v y = W i y := by
    intro i y hy
    have hyU := hSsub i hy
    exact tendsto_nhds_unique (hptW (j y) y (hballS _ y hy.1 (hj y hyU))) (hptW i y hy)
  refine ⟨φ, hφ, v, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro x hx
    refine ⟨ball (p (j x)) (d (j x)), isOpen_ball, hj x hx, ?_⟩
    exact ((hWs (j x)).mono fun y hy => hballS _ y hy.1.1 hy.2).congr fun y hy =>
      hvW (j x) y (hballS _ y hy.1.1 hy.2)
  · intro K hK hKc m
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc]
    apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
    intro x hx
    set i := j (x) with hi
    have hxi : x ∈ ball (p i) (d i) := hj x (hK hx)
    refine ⟨K ∩ ball (p i) (d i), inter_mem_nhdsWithin K (isOpen_ball.mem_nhds hxi), ?_⟩
    have hKi : K ∩ closedBall (p i) (d i) ⊆ S i := fun y hy =>
      ⟨(hK hy.1).1, closedBall_subset_closedBall (by linarith [hdpos i]) hy.2⟩
    have h := (hcW i _ hKi (hKc.inter_right isClosed_closedBall) m).mono
      (inter_subset_inter_right K ball_subset_closedBall)
    have h2b : ∀ y ∈ K ∩ ball (p i) (d i), y ∈ ball (p i) (2 * d i) := fun y hy =>
      ball_subset_ball (by linarith [hdpos i]) hy.2
    refine (h.congr (Eventually.of_forall fun n y hy => hwb i _ m y (h2b y hy))).congr_right
      fun y hy => ?_
    have hy2 := h2b y hy
    rw [hwb i _ m y hy2, ← iteratedFDerivWithin_inter_open isOpen_ball hy2,
      ← iteratedFDerivWithin_inter_open (f := v) isOpen_ball hy2]
    refine (iteratedFDerivWithin_congr (fun z hz => ?_) (show y ∈ s ∩ ball (p i) (2 * d i) from ⟨(hK hy.1).1, hy2⟩) m)
    exact (hvW i z ⟨hz.1, ball_subset_closedBall hz.2⟩).symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem solution
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {s : Set X} (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (U : Set X) (hU : IsOpen U)
    (f : ℕ → X → Y) (hf : ∀ ν, ContDiffOn ℝ ∞ (f ν) (s ∩ U))
    (hb : ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ, ∃ M : ℝ, ∀ᶠ ν in atTop, ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (f ν) s x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → Y, ContDiffOn ℝ ∞ v (s ∩ U) ∧
      ∀ K ⊆ s ∩ U, IsCompact K → ∀ m : ℕ,
        TendstoUniformlyOn (fun ν => iteratedFDerivWithin ℝ m (f (φ ν)) s)
          (iteratedFDerivWithin ℝ m v s) atTop K :=
  gbb1_ext hs hs' U hU f hf hb
