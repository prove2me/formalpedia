-- Prove2me | solution 1 for Lyu2026GHZDepth.cor1_flip
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T16:37:36.579585+00:00
-- url     : https://prove2.me/submissions/92713634-069d-47bd-be30-b3bef092d0f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Theorems.hex_76.hex_8c.Thm_Lyu2026GHZDepth_thm2_if
import Theorems.hex_bd.hex_bc.Thm_Lyu2026GHZDepth_lemma3_witness
import Theorems.hex_9d.hex_7e.Thm_Lyu2026GHZDepth_isCovering_one
import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Corollary 1 of Lyu (2026) from the "if" half of Theorem 2 (single-coherence X states), Lemma 3 (witnesses)
and strong duality of the weighted covering LP. The conic-duality core (`LGHZ26LP`) is the
argument used for the unweighted LP in the accepted proof of `lp_duality`. -/

namespace LGHZ26LP

open Finset

section ConeClosed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {κ : Type*}

def hwcCone (u : κ → F) (t : Finset κ) : Set F :=
  {x | ∃ l : κ → ℝ, (∀ k ∈ t, 0 ≤ l k) ∧ x = ∑ k ∈ t, l k • u k}

lemma hwc_carath [DecidableEq κ] (u : κ → F) : ∀ t : Finset κ, ∀ x ∈ hwcCone u t,
    ∃ t' ⊆ t, LinearIndependent ℝ (fun k : t' => u k) ∧ x ∈ hwcCone u t' := by
  intro t
  induction t using Finset.strongInduction with
  | H t ih =>
  rintro x ⟨l, hl0, hx⟩
  by_cases hli : LinearIndependent ℝ (fun k : t => u k)
  · exact ⟨t, subset_rfl, hli, l, hl0, hx⟩
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨g, hg, i0, hi0⟩ := hli
  obtain ⟨μ, hμ, k1, hk1t, hk1⟩ : ∃ μ : κ → ℝ, ∑ k ∈ t, μ k • u k = 0 ∧
      ∃ k ∈ t, 0 < μ k := by
    set μ0 : κ → ℝ := fun k => if h : k ∈ t then g ⟨k, h⟩ else 0
    have hs : ∑ k ∈ t, μ0 k • u k = 0 := by
      rw [← hg, ← Finset.sum_coe_sort t]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [μ0, i.2]
    have hμi : μ0 i0 ≠ 0 := by simp [μ0, i0.2, hi0]
    rcases hμi.lt_or_gt with h | h
    · refine ⟨fun k => -μ0 k, ?_, i0, i0.2, by linarith⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hs, neg_zero]
    · exact ⟨μ0, hs, i0, i0.2, h⟩
  set P := t.filter (fun k => 0 < μ k)
  have hP : P.Nonempty := ⟨k1, Finset.mem_filter.2 ⟨hk1t, hk1⟩⟩
  obtain ⟨k0, hk0P, hθ⟩ := Finset.exists_mem_eq_inf' hP (fun k => l k / μ k)
  set θ := P.inf' hP (fun k => l k / μ k)
  have hk0 := Finset.mem_filter.1 hk0P
  have hθ0 : 0 ≤ θ := by rw [hθ]; exact div_nonneg (hl0 k0 hk0.1) hk0.2.le
  set l' : κ → ℝ := fun k => l k - θ * μ k
  have hl'0 : ∀ k ∈ t, 0 ≤ l' k := by
    intro k hk
    simp only [l']
    rcases le_or_gt (μ k) 0 with h | h
    · nlinarith [hl0 k hk]
    · have : θ ≤ l k / μ k := Finset.inf'_le _ (Finset.mem_filter.2 ⟨hk, h⟩)
      rw [le_div_iff₀ h] at this; linarith
  have hl'k0 : l' k0 = 0 := by
    simp only [l']; rw [hθ]; field_simp [hk0.2.ne']; ring
  have hx' : x = ∑ k ∈ t.erase k0, l' k • u k := by
    rw [Finset.sum_erase _ (by rw [hl'k0, zero_smul])]
    simp only [l', sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hμ,
      smul_zero, sub_zero]
    exact hx
  obtain ⟨t', ht', hli, hmem⟩ := ih (t.erase k0) (Finset.erase_ssubset hk0.1) x
    ⟨l', fun k hk => hl'0 k (Finset.mem_of_mem_erase hk), hx'⟩
  exact ⟨t', ht'.trans (Finset.erase_subset _ _), hli, hmem⟩

lemma hwc_cone_closed_li (u : κ → F) (t : Finset κ)
    (hli : LinearIndependent ℝ (fun k : t => u k)) : IsClosed (hwcCone u t) := by
  classical
  let L : (t → ℝ) →ₗ[ℝ] F := ∑ i : t, (LinearMap.proj i : (t → ℝ) →ₗ[ℝ] ℝ).smulRight (u i)
  have hL : ∀ g, L g = ∑ i : t, g i • u i := fun g => by simp [L]
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    rw [hL] at hg
    funext i
    exact Fintype.linearIndependent_iff.1 hli g hg i
  have hemb := LinearMap.isClosedEmbedding_of_injective hker
  have heq : hwcCone u t = L '' {g | ∀ i, 0 ≤ g i} := by
    ext x
    constructor
    · rintro ⟨l, hl0, rfl⟩
      refine ⟨fun i => l i, fun i => hl0 i i.2, ?_⟩
      rw [hL, ← Finset.sum_coe_sort t]
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fun k => if h : k ∈ t then g ⟨k, h⟩ else 0, fun k hk => by dsimp only; rw [dif_pos hk]; exact hg _, ?_⟩
      rw [hL, ← Finset.sum_coe_sort t]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
  rw [heq]
  apply hemb.isClosedMap
  have : {g : t → ℝ | ∀ i, 0 ≤ g i} = ⋂ i, {g | 0 ≤ g i} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

lemma hwc_cone_closed [Fintype κ] (u : κ → F) : IsClosed (hwcCone u Finset.univ) := by
  classical
  have heq : hwcCone u Finset.univ =
      ⋃ t : {t : Finset κ // LinearIndependent ℝ (fun k : t => u k)}, hwcCone u t.1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨t', _, hli, hmem⟩ := hwc_carath u Finset.univ x hx
      exact Set.mem_iUnion.2 ⟨⟨t', hli⟩, hmem⟩
    · intro hx
      obtain ⟨⟨t', _⟩, l, hl0, rfl⟩ := Set.mem_iUnion.1 hx
      refine ⟨fun k => if k ∈ t' then l k else 0, fun k _ => by
        dsimp only
        split_ifs with h
        · exact hl0 k h
        · exact le_rfl, ?_⟩
      simp only [ite_smul, zero_smul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [heq]
  exact isClosed_iUnion_of_finite fun t => hwc_cone_closed_li u t.1 t.2

/-- Farkas: a point outside the closed cone generated by `u` is separated. -/
lemma cone_sep [Fintype κ] (u : κ → F) (b : F) (hb : b ∉ hwcCone u Finset.univ) :
    ∃ f : F →L[ℝ] ℝ, (∀ k, 0 ≤ f (u k)) ∧ f b < 0 := by
  classical
  set C := hwcCone u Finset.univ
  have hCc : IsClosed C := hwc_cone_closed u
  have hCconv : Convex ℝ C := by
    rintro x ⟨l, hl, rfl⟩ y ⟨l', hl', rfl⟩ a a' ha ha' _
    refine ⟨fun k => a * l k + a' * l' k, fun k _ => by
      have := hl k (Finset.mem_univ k); have := hl' k (Finset.mem_univ k); positivity, ?_⟩
    simp only [Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  have hdisj : Disjoint ({b} : Set F) C := Set.disjoint_singleton_left.2 hb
  obtain ⟨f, u0, u1, hfq, hu, hfC⟩ := geometric_hahn_banach_compact_closed (convex_singleton _)
    isCompact_singleton hCconv hCc hdisj
  have h0C : (0 : F) ∈ C := ⟨0, fun _ _ => le_rfl, by simp⟩
  have hu1 : u1 < 0 := by have := hfC 0 h0C; rwa [map_zero] at this
  have hsmul : ∀ x ∈ C, ∀ s : ℝ, 0 ≤ s → s • x ∈ C := by
    rintro x ⟨l, hl, rfl⟩ s hs
    exact ⟨fun k => s * l k, fun k hk => mul_nonneg hs (hl k hk), by
      simp only [Finset.smul_sum, mul_smul]⟩
  have hfnn : ∀ x ∈ C, 0 ≤ f x := by
    intro x hx
    by_contra hneg; push Not at hneg
    have := hfC _ (hsmul x hx (u1 / f x) (div_nonneg_of_nonpos hu1.le hneg.le))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at this
    exact lt_irrefl _ this
  have huk : ∀ k, u k ∈ C := by
    intro k
    refine ⟨Pi.single k 1, fun j _ => by
      rcases eq_or_ne j k with rfl | hj
      · simp
      · simp [Pi.single_apply, hj], ?_⟩
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  refine ⟨f, fun k => hfnn _ (huk k), ?_⟩
  have := hfq b rfl
  linarith

end ConeClosed

section LP

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  (P : κ → Prop) [DecidablePred P] (M : κ → ι → ℝ) (c : ι → ℝ)

def Cov (y : ι → ℝ) : Prop := (∀ i, 0 ≤ y i) ∧ ∀ p, P p → 1 ≤ ∑ i, M p i * y i

def Pack (β : κ → ℝ) : Prop :=
  (∀ p, 0 ≤ β p) ∧ ∀ i, ∑ p ∈ univ.filter P, β p * M p i ≤ c i

lemma weak {y : ι → ℝ} {β : κ → ℝ} (hy : Cov P M y) (hβ : Pack P M c β) :
    ∑ p ∈ univ.filter P, β p ≤ ∑ i, c i * y i := by
  calc ∑ p ∈ univ.filter P, β p ≤ ∑ p ∈ univ.filter P, β p * ∑ i, M p i * y i := by
        refine Finset.sum_le_sum fun p hp => ?_
        have := hy.2 p (Finset.mem_filter.1 hp).2
        nlinarith [hβ.1 p]
    _ = ∑ i, (∑ p ∈ univ.filter P, β p * M p i) * y i := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, c i * y i := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (hβ.2 i) (hy.1 i)

lemma strong (hc : ∀ i, 0 ≤ c i) {y0 : ι → ℝ} (hy0 : Cov P M y0)
    (hmin : ∀ y, Cov P M y → ∑ i, c i * y0 i ≤ ∑ i, c i * y i) :
    ∃ β, Pack P M c β ∧ ∑ i, c i * y0 i ≤ ∑ p ∈ univ.filter P, β p := by
  classical
  set D := ∑ i, c i * y0 i
  let u : κ ⊕ (ι ⊕ Unit) → (ι → ℝ) × ℝ := fun k =>
    match k with
    | Sum.inl p => if P p then (M p, -1) else 0
    | Sum.inr (Sum.inl i) => (Pi.single i 1, 0)
    | Sum.inr (Sum.inr _) => (0, 1)
  let b : (ι → ℝ) × ℝ := (c, -D)
  by_cases hb : b ∈ hwcCone u Finset.univ
  · obtain ⟨l, hl0, hbl⟩ := hb
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hbl
    have h1 := congrArg Prod.fst hbl
    have h2 := congrArg Prod.snd hbl
    simp only [b, u, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
      Prod.smul_snd, smul_ite, smul_zero, apply_ite Prod.fst, apply_ite Prod.snd, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, mul_neg, mul_one, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.univ_unit, Finset.sum_singleton, zero_add] at h1 h2
    refine ⟨fun p => l (Sum.inl p), ⟨fun p => hl0 _ (Finset.mem_univ _), fun i => ?_⟩, ?_⟩
    · have := congrFun h1 i
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        apply_ite (fun f : ι → ℝ => f i), Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero,
        add_zero] at this
      have hli := hl0 (Sum.inr (Sum.inl i)) (Finset.mem_univ _)
      simp only [Finset.sum_filter] at this ⊢
      linarith
    · have hlu := hl0 (Sum.inr (Sum.inr ())) (Finset.mem_univ _)
      simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at h2
      linarith
  · exfalso
    obtain ⟨f, hfu, hfb⟩ := cone_sep u b hb
    set y : ι → ℝ := fun i => f (Pi.single i 1, 0)
    set r : ℝ := f (0, 1)
    have hf : ∀ x s, f (x, s) = ∑ i, x i * y i + s * r := by
      intro x s
      have : ((x, s) : (ι → ℝ) × ℝ) = ∑ i, x i • ((Pi.single i 1 : ι → ℝ), (0:ℝ)) + s • ((0 : ι → ℝ), (1:ℝ)) := by
        ext j
        · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      rw [this, map_add, map_sum, map_smul]
      simp only [map_smul, smul_eq_mul, y, r]
    have hy0' : ∀ i, 0 ≤ y i := fun i => hfu (Sum.inr (Sum.inl i))
    have hr : 0 ≤ r := hfu (Sum.inr (Sum.inr ()))
    have hrow : ∀ p, P p → r ≤ ∑ i, M p i * y i := by
      intro p hp
      have := hfu (Sum.inl p)
      simp only [u, hp, if_true] at this
      rw [hf] at this; linarith
    have hfb' : ∑ i, c i * y i - D * r < 0 := by
      simp only [b] at hfb; rw [hf] at hfb; linarith
    rcases hr.lt_or_eq with hr | hr
    · have hcov : Cov P M (fun i => y i / r) := by
        refine ⟨fun i => div_nonneg (hy0' i) hr.le, fun p hp => ?_⟩
        have : ∑ i, M p i * (y i / r) = (∑ i, M p i * y i) / r := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, le_div_iff₀ hr]; linarith [hrow p hp]
      have := hmin _ hcov
      have e : ∑ i, c i * (y i / r) = (∑ i, c i * y i) / r := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e, le_div_iff₀ hr] at this
      linarith
    · rw [← hr] at hfb'
      have : 0 ≤ ∑ i, c i * y i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hy0' i)
      linarith

end LP
end LGHZ26LP

namespace LGHZ26Cor1

open Finset Lyu2026GHZDepth Classical

noncomputable def Mm (N : ℕ) (π : QPartition N) (A : Finset (Fin N)) : ℝ :=
  if A ∈ cutReps N ∧ CutIn π A then 1 else 0

noncomputable def cw {N : ℕ} (w : Finset (Fin N) → ℝ) (A : Finset (Fin N)) : ℝ :=
  if A ∈ cutReps N then w A else 0

/-- weighted value `∑_A w_A y_A` of a covering -/
noncomputable def wval (N : ℕ) (w y : Finset (Fin N) → ℝ) : ℝ := ∑ A ∈ cutReps N, w A * y A

lemma sum_Mm {N : ℕ} (π : QPartition N) (y : Finset (Fin N) → ℝ) :
    ∑ A, Mm N π A * y A = ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A := by
  simp only [Mm, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext A; simp [Finset.mem_filter]

lemma sum_cw {N : ℕ} (w y : Finset (Fin N) → ℝ) : ∑ A, cw w A * y A = wval N w y := by
  simp only [cw, ite_mul, zero_mul, wval]
  rw [← Finset.sum_filter]
  congr 1
  ext A; simp

lemma cov_iff {N k : ℕ} (y : Finset (Fin N) → ℝ) :
    LGHZ26LP.Cov (fun π : QPartition N => IsKPartition k π) (Mm N) y ↔ IsCovering N k y := by
  simp only [LGHZ26LP.Cov, IsCovering, sum_Mm]

lemma truncate {N k : ℕ} {y : Finset (Fin N) → ℝ} (hy : IsCovering N k y) :
    IsCovering N k (fun A => min (y A) 1) := by
  refine ⟨fun A => le_min (hy.1 A) zero_le_one, fun π hπ => ?_⟩
  by_cases h : ∃ A ∈ (cutReps N).filter (fun A => CutIn π A), 1 ≤ y A
  · obtain ⟨A, hA, h1⟩ := h
    calc (1:ℝ) = min (y A) 1 := by rw [min_eq_right h1]
      _ ≤ _ := Finset.single_le_sum (f := fun A => min (y A) 1)
          (fun B _ => le_min (hy.1 B) zero_le_one) hA
  · push Not at h
    calc (1:ℝ) ≤ _ := hy.2 π hπ
      _ = _ := Finset.sum_congr rfl fun A hA => (min_eq_left (h A hA).le).symm

/-- The weighted covering LP attains its minimum (weights `w ≥ 0`). -/
lemma exists_opt_w (N k : ℕ) (w : Finset (Fin N) → ℝ) (hw : ∀ A, 0 ≤ w A) :
    ∃ y0, IsCovering N k y0 ∧ ∀ y, IsCovering N k y → wval N w y0 ≤ wval N w y := by
  set T : Set (Finset (Fin N) → ℝ) := {y | ∀ π : QPartition N, IsKPartition k π →
    1 ≤ ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A}
  have hT : IsClosed T := by
    have : T = ⋂ π : QPartition N, ⋂ (_ : IsKPartition k π),
        {y | 1 ≤ ∑ A ∈ (cutReps N).filter (fun A => CutIn π A), y A} := by
      ext y; simp [T]
    rw [this]
    exact isClosed_iInter fun π => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finsetSum _ fun A _ => continuous_apply A)
  set S := Set.Icc (0 : Finset (Fin N) → ℝ) 1 ∩ T
  have hS : IsCompact S := isCompact_Icc.inter_right hT
  have hone : (fun _ => (1:ℝ)) ∈ S :=
    ⟨⟨fun _ => zero_le_one, le_rfl⟩, (isCovering_one N k).2⟩
  obtain ⟨y0, hy0S, hmin⟩ := hS.exists_isMinOn ⟨_, hone⟩
    (continuous_finsetSum _ fun A _ => continuous_const.mul (continuous_apply A)).continuousOn
    (f := wval N w)
  have hcovS : ∀ y ∈ S, IsCovering N k y := fun y hy => ⟨fun A => hy.1.1 A, hy.2⟩
  refine ⟨y0, hcovS y0 hy0S, fun y hy => ?_⟩
  have ht := truncate hy
  have htS : (fun A => min (y A) 1) ∈ S :=
    ⟨⟨fun A => le_min (hy.1 A) zero_le_one, fun A => min_le_right _ _⟩, ht.2⟩
  refine (hmin htS).trans ?_
  exact Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw A)

/-- Strong duality for the weighted LP: an optimal covering `y0` is matched by a packing with
capacities `w`. -/
lemma strong_w {N k : ℕ} (w : Finset (Fin N) → ℝ) (hw : ∀ A, 0 ≤ w A)
    {y0 : Finset (Fin N) → ℝ} (hy0 : IsCovering N k y0)
    (hmin : ∀ y, IsCovering N k y → wval N w y0 ≤ wval N w y) :
    ∃ β : QPartition N → ℝ, (∀ π, 0 ≤ β π) ∧
      (∀ A ∈ cutReps N,
        ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ CutIn π A),
          β π ≤ w A) ∧
      ∑ π ∈ (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π), β π =
        wval N w y0 := by
  have hc : ∀ A, 0 ≤ cw w A := fun A => by unfold cw; split_ifs <;> simp [hw A]
  obtain ⟨β, hβ, hβv⟩ := LGHZ26LP.strong (fun π : QPartition N => IsKPartition k π) (Mm N) (cw w)
    hc ((cov_iff y0).2 hy0) (by
      intro y hy; rw [sum_cw, sum_cw]; exact hmin y ((cov_iff y).1 hy))
  have hwk := LGHZ26LP.weak (fun π : QPartition N => IsKPartition k π) (Mm N) (cw w)
    ((cov_iff y0).2 hy0) hβ
  rw [sum_cw] at hβv hwk
  refine ⟨β, hβ.1, fun A hA => ?_, le_antisymm hwk hβv⟩
  have := hβ.2 A
  simp only [Mm, cw, hA, true_and, if_true, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter] at this
  exact this

/-! Strings that are neither `0^N` nor `1^N` are cut strings. -/

lemma bc_iff_cutIn {N : ℕ} (hN0 : 0 < N) (π : QPartition N) (z : Str N) :
    BlockConst π z ↔ CutIn π ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) := by
  set A := (univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩) with hA
  have hmem : ∀ i, i ∈ A ↔ z i ≠ z ⟨0, hN0⟩ := fun i => by simp [hA]
  constructor
  · intro hc B hB
    obtain ⟨i0, hi0⟩ := π.nonempty_of_mem_parts hB
    by_cases hz : z i0 = z ⟨0, hN0⟩
    · right
      rw [Finset.disjoint_left]
      intro j hj hjA
      rw [hmem] at hjA
      exact hjA (by rw [hc B hB j hj i0 hi0]; exact hz)
    · left
      intro j hj
      rw [hmem]
      rw [hc B hB j hj i0 hi0]; exact hz
  · intro hc B hB i hi j hj
    rcases hc B hB with hsub | hdis
    · have h1 := (hmem i).1 (hsub hi)
      have h2 := (hmem j).1 (hsub hj)
      cases hzi : z i <;> cases hzj : z j <;> cases hz0 : z ⟨0, hN0⟩ <;> simp_all
    · have h1 : i ∉ A := Finset.disjoint_left.1 hdis hi
      have h2 : j ∉ A := Finset.disjoint_left.1 hdis hj
      rw [hmem] at h1 h2
      push Not at h1 h2
      rw [h1, h2]

lemma cutRep_of_nonconst {N : ℕ} (hN0 : 0 < N) (z : Str N) (hz0 : z ≠ zeroStr N)
    (hz1 : z ≠ oneStr N) :
    ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) ∈ cutReps N := by
  unfold cutReps
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have hall : ∀ i, z i = z ⟨0, hN0⟩ := fun i => by simpa using hne (mem_univ i)
    cases hc : z ⟨0, hN0⟩
    · apply hz0; funext i; rw [hall i, hc]; rfl
    · apply hz1; funext i; rw [hall i, hc]; rfl
  · intro i hi
    have : i = ⟨0, hN0⟩ := Fin.ext hi
    subst this
    simp

lemma cut_or_flip {N : ℕ} (hN0 : 0 < N) (z : Str N) :
    z = cutStr ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩)) ∨
      z = flipStr (cutStr ((univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩))) := by
  cases hz : z ⟨0, hN0⟩
  · right; funext i
    simp only [flipStr, cutStr, mem_filter, mem_univ, true_and, hz]
    cases z i <;> simp
  · left; funext i
    simp only [cutStr, mem_filter, mem_univ, true_and, hz]
    cases z i <;> simp

lemma flip_zero (N : ℕ) : flipStr (zeroStr N) = oneStr N := by
  funext i; simp [flipStr, zeroStr, oneStr]

/-! Positivity facts. -/

open ComplexOrder in
lemma diag_re_nonneg {N : ℕ} {σ : Op N} (hpsd : σ.PosSemidef) (z : Str N) : 0 ≤ (σ z z).re := by
  have := hpsd.diag_nonneg (i := z)
  exact (Complex.le_def.mp this).1

open ComplexOrder in
lemma diag_im {N : ℕ} {σ : Op N} (hpsd : σ.PosSemidef) (z : Str N) : (σ z z).im = 0 := by
  have := hpsd.diag_nonneg (i := z)
  exact ((Complex.le_def.mp this).2).symm

open ComplexOrder in
/-- The `2 × 2` principal minor on `{u, v}` is nonnegative: `|σ(u,v)|² ≤ σ(u,u) σ(v,v)`. -/
lemma coh_sq_le {N : ℕ} {σ : Op N} (hpsd : σ.PosSemidef) (u v : Str N) :
    ‖σ u v‖ ^ 2 ≤ (σ u u).re * (σ v v).re := by
  have hsub := hpsd.submatrix (![u, v] : Fin 2 → Str N)
  have hdet := hsub.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  rw [← hpsd.isHermitian.apply v u] at hdet
  have hre := (Complex.le_def.mp hdet).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, diag_im hpsd u, diag_im hpsd v,
    mul_zero, sub_zero] at hre
  rw [Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
  have hn : ‖σ u v‖ ^ 2 = (σ u v).re * (σ u v).re + (σ u v).im * (σ u v).im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hn]
  linarith

lemma muTilt_zero {N : ℕ} (π : QPartition N) (z : Str N) :
    muTilt π (fun _ => 0) z = if BlockConst π z then 1 else 0 := by
  unfold muTilt
  split_ifs <;> simp

open ComplexOrder in
theorem cor1_main {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ)
    (hflip : ∀ z, σ (flipStr z) (flipStr z) = σ z z) :
    IsKProducible k σ ↔
      ‖σ (zeroStr N) (oneStr N)‖ ≤
        sInf ((fun y => ∑ A ∈ cutReps N, (σ (cutStr A) (cutStr A)).re * y A) ''
          {y | IsCovering N k y}) := by
  have hN0 : 0 < N := by omega
  set w : Finset (Fin N) → ℝ := fun A => (σ (cutStr A) (cutStr A)).re with hwdef
  have hw : ∀ A, 0 ≤ w A := fun A => diag_re_nonneg hpsd _
  obtain ⟨y0, hy0, hmin⟩ := exists_opt_w N k w hw
  have hInf : sInf ((fun y => ∑ A ∈ cutReps N, (σ (cutStr A) (cutStr A)).re * y A) ''
      {y | IsCovering N k y}) = wval N w y0 := by
    apply IsLeast.csInf_eq
    exact ⟨⟨y0, hy0, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩
  rw [hInf]
  set C := ‖σ (zeroStr N) (oneStr N)‖ with hC
  set V := wval N w y0 with hV
  constructor
  · -- only if: Lemma 3 with flip-symmetric populations
    intro hprod
    have h3 := lemma3_witness hkN hy0 hprod
    have heq : ∀ A ∈ cutReps N, y0 A * Real.sqrt ((σ (cutStr A) (cutStr A)).re *
        (σ (flipStr (cutStr A)) (flipStr (cutStr A))).re) = w A * y0 A := by
      intro A _
      rw [hflip, Real.sqrt_mul_self (hw A)]
      ring
    rw [Finset.sum_congr rfl heq] at h3
    exact h3
  · -- if: an optimal weighted packing, rescaled, solves the program of Theorem 2 with zero tilts
    intro hCV
    obtain ⟨β, hβ0, hβcap, hβv⟩ := strong_w w hw hy0 hmin
    have hC0 : 0 ≤ C := norm_nonneg _
    set t : ℝ := if 0 < V then C / V else 0 with htdef
    have ht0 : 0 ≤ t := by
      simp only [htdef]; split_ifs with h
      · exact div_nonneg hC0 h.le
      · exact le_rfl
    have ht1 : t ≤ 1 := by
      simp only [htdef]; split_ifs with h
      · rw [div_le_one h]; exact hCV
      · exact zero_le_one
    have htV : t * V = C := by
      simp only [htdef]; split_ifs with h
      · field_simp
      · have hV0 : V ≤ 0 := not_lt.mp h
        linarith
    set c : QPartition N → ℝ := fun π => t * β π with hcdef
    refine thm2_if hN hk1 hkN hpsd htr hX (c := c) (s := fun _ _ => 0)
      (fun π => mul_nonneg ht0 (hβ0 π)) ?_ ?_
    · simp only [hcdef]
      rw [← Finset.mul_sum, hβv, htV]
    · intro z
      simp only [muTilt_zero, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, Finset.filter_filter]
      by_cases h01 : z = zeroStr N ∨ z = oneStr N
      · -- the GHZ strings: every partition is block-constant there
        have hbc : ∀ π : QPartition N, BlockConst π z := by
          intro π B _ i _ j _
          rcases h01 with h | h <;> subst h <;> rfl
        have hfe : (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ BlockConst π z) =
            (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π) := by
          ext π; simp [hbc π]
        rw [hfe]
        simp only [hcdef]
        rw [← Finset.mul_sum, hβv, htV]
        have hsq := coh_sq_le hpsd (zeroStr N) (oneStr N)
        have h10 : (σ (oneStr N) (oneStr N)).re = (σ (zeroStr N) (zeroStr N)).re := by
          rw [← flip_zero N, hflip]
        rw [h10] at hsq
        have hp0 := diag_re_nonneg hpsd (zeroStr N)
        have hCle : C ≤ (σ (zeroStr N) (zeroStr N)).re := by
          rw [hC]
          nlinarith [norm_nonneg (σ (zeroStr N) (oneStr N))]
        rcases h01 with h | h
        · rw [h]; exact hCle
        · rw [h, h10]; exact hCle
      · push Not at h01
        set A := (univ : Finset (Fin N)).filter (fun i => z i ≠ z ⟨0, hN0⟩) with hAdef
        have hA : A ∈ cutReps N := cutRep_of_nonconst hN0 z h01.1 h01.2
        have hfe : (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ BlockConst π z) =
            (univ : Finset (QPartition N)).filter (fun π => IsKPartition k π ∧ CutIn π A) := by
          ext π; simp [bc_iff_cutIn hN0 π z, hAdef]
        rw [hfe]
        simp only [hcdef]
        rw [← Finset.mul_sum]
        have hpz : (σ z z).re = w A := by
          rcases cut_or_flip hN0 z with h | h
          · rw [hwdef]; dsimp only; rw [← hAdef] at h; rw [← h]
          · rw [hwdef]; dsimp only; rw [← hAdef] at h; rw [h, hflip]
        rw [hpz]
        have hcap := hβcap A hA
        have hsum0 : 0 ≤ ∑ π ∈ (univ : Finset (QPartition N)).filter
            (fun π => IsKPartition k π ∧ CutIn π A), β π :=
          Finset.sum_nonneg fun π _ => hβ0 π
        calc t * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right ht1 hsum0
          _ ≤ w A := by rw [one_mul]; exact hcap

end LGHZ26Cor1

open LGHZ26Cor1 Lyu2026GHZDepth Finset

open ComplexOrder in
theorem solution {N k : ℕ} (hN : 2 ≤ N) (hk1 : 1 ≤ k) (hkN : k < N) {σ : Op N}
    (hpsd : σ.PosSemidef) (htr : σ.trace = 1) (hX : IsSingleCoherenceX σ)
    (hflip : ∀ z, σ (flipStr z) (flipStr z) = σ z z) :
    IsKProducible k σ ↔
      ‖σ (zeroStr N) (oneStr N)‖ ≤
        sInf ((fun y => ∑ A ∈ cutReps N, (σ (cutStr A) (cutStr A)).re * y A) ''
          {y | IsCovering N k y}) :=
  cor1_main hN hk1 hkN hpsd htr hX hflip
