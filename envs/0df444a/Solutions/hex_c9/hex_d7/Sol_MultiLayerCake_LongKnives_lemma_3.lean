-- Prove2me | solution 1 for MultiLayerCake.LongKnives.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:28:03.256652+00:00
-- url     : https://prove2.me/submissions/49644099-0d1d-4093-a04e-02648ba5a809

import Mathlib
import Definitions.hex_0f.hex_bf.Def_MultiLayerCake_LongKnives_Model
set_option autoImplicit false

namespace MultiLayerCake.LongKnives

open MeasureTheory Filter Topology

section helpers
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

open Classical in
noncomputable def SS (x : V G → ℝ) : Finset (V G) := Finset.univ.filter (fun v => x v ≠ 0)

noncomputable def rr (𝔓 : Procedure G) (x : V G → ℝ) : G → Fin (2 * Fintype.card G - 1) := 𝔓.P (SS x)

noncomputable def lenf (𝔓 : Procedure G) (x : V G → ℝ) (c : G) : ℝ := x (rr 𝔓 x c, c)

open Classical in
noncomputable def lof (𝔓 : Procedure G) (x : V G → ℝ) (c : G) : ℝ :=
  ∑ c' ∈ Finset.univ.filter (fun c' => rr 𝔓 x c' < rr 𝔓 x c), lenf 𝔓 x c'

open Classical in
noncomputable def hif (𝔓 : Procedure G) (x : V G → ℝ) (c : G) : ℝ :=
  ∑ c' ∈ Finset.univ.filter (fun c' => rr 𝔓 x c' ≤ rr 𝔓 x c), lenf 𝔓 x c'

lemma encode_eq {m : ℕ} (𝔓 : Procedure G) (h : Fin m → G) (x : V G → ℝ) (g : G) (ℓ : Fin m) :
    encode 𝔓 h x g ℓ = Set.Icc (lof 𝔓 x (g - h ℓ)) (hif 𝔓 x (g - h ℓ)) := by
  classical
  unfold encode lof hif lenf rr SS
  congr

lemma SS_nonempty {x : V G → ℝ} (hx : x ∈ chessboard G) : (SS x).Nonempty := by
  classical
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have : ∀ v, x v = 0 := by
    intro v; by_contra hv
    have : v ∈ SS x := by simp [SS, hv]
    rw [hne] at this; simp at this
  have h1 := hx.2.1
  simp [this] at h1

lemma SS_rook {x : V G → ℝ} (hx : x ∈ chessboard G) : IsRookSet (SS x) := by
  intro v hv v' hv' hne
  simp [SS] at hv hv'
  exact hx.2.2 v v' hv hv' hne

lemma rr_spec {x : V G → ℝ} (𝔓 : Procedure G) (hx : x ∈ chessboard G) {v : V G} (hv : v ∈ SS x) :
    rr 𝔓 x v.2 = v.1 := 𝔓.contains _ (SS_nonempty hx) (SS_rook hx) v hv

lemma rr_inj {x : V G → ℝ} (𝔓 : Procedure G) (hx : x ∈ chessboard G) : Function.Injective (rr 𝔓 x) :=
  𝔓.injective _ (SS_nonempty hx) (SS_rook hx)

lemma lenf_nonneg {x : V G → ℝ} (𝔓 : Procedure G) (hx : x ∈ chessboard G) (c : G) : 0 ≤ lenf 𝔓 x c :=
  hx.1 _

lemma hif_sub_lof {x : V G → ℝ} (𝔓 : Procedure G) (hx : x ∈ chessboard G) (c : G) :
    hif 𝔓 x c - lof 𝔓 x c = lenf 𝔓 x c := by
  classical
  unfold hif lof
  have : Finset.univ.filter (fun c' => rr 𝔓 x c' ≤ rr 𝔓 x c)
      = insert c (Finset.univ.filter (fun c' => rr 𝔓 x c' < rr 𝔓 x c)) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hle
      rcases hle.lt_or_eq with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (rr_inj 𝔓 hx heq)
    · rintro (rfl | hlt)
      · exact le_rfl
      · exact hlt.le
  rw [this, Finset.sum_insert (by simp)]
  ring

lemma vol_symmDiff_le (a b a' b' : ℝ) :
    (volume (symmDiff (Set.Icc a b) (Set.Icc a' b'))).toReal ≤ |a - a'| + |b - b'| := by
  have hsub : symmDiff (Set.Icc a b) (Set.Icc a' b') ⊆
      (Set.Ico a a' ∪ Set.Ico a' a) ∪ (Set.Ioc b' b ∪ Set.Ioc b b') := by
    intro y hy
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [Set.mem_Icc, not_and_or, not_le] at h1 h2
      rcases h2 with h2 | h2
      · exact Or.inl (Or.inl ⟨h1.1, h2⟩)
      · exact Or.inr (Or.inl ⟨h2, h1.2⟩)
    · simp only [Set.mem_Icc, not_and_or, not_le] at h1 h2
      rcases h2 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1.1, h2⟩)
      · exact Or.inr (Or.inr ⟨h2, h1.2⟩)
  have hle : volume (symmDiff (Set.Icc a b) (Set.Icc a' b')) ≤
      ENNReal.ofReal |a - a'| + ENNReal.ofReal |b - b'| := by
    calc volume (symmDiff (Set.Icc a b) (Set.Icc a' b'))
        ≤ volume ((Set.Ico a a' ∪ Set.Ico a' a) ∪ (Set.Ioc b' b ∪ Set.Ioc b b')) := measure_mono hsub
      _ ≤ volume (Set.Ico a a' ∪ Set.Ico a' a) + volume (Set.Ioc b' b ∪ Set.Ioc b b') :=
          measure_union_le _ _
      _ ≤ (volume (Set.Ico a a') + volume (Set.Ico a' a)) + (volume (Set.Ioc b' b) + volume (Set.Ioc b b')) :=
          add_le_add (measure_union_le _ _) (measure_union_le _ _)
      _ = (ENNReal.ofReal (a' - a) + ENNReal.ofReal (a - a')) + (ENNReal.ofReal (b - b') + ENNReal.ofReal (b' - b)) := by
          simp [Real.volume_Ico, Real.volume_Ioc]
      _ ≤ _ := by
          have e1 : ENNReal.ofReal (a' - a) + ENNReal.ofReal (a - a') = ENNReal.ofReal |a - a'| := by
            rcases le_total a a' with h | h
            · rw [ENNReal.ofReal_of_nonpos (by linarith : a - a' ≤ 0), abs_of_nonpos (by linarith)]
              simp
            · rw [ENNReal.ofReal_of_nonpos (by linarith : a' - a ≤ 0), abs_of_nonneg (by linarith)]
              simp
          have e2 : ENNReal.ofReal (b - b') + ENNReal.ofReal (b' - b) = ENNReal.ofReal |b - b'| := by
            rcases le_total b b' with h | h
            · rw [ENNReal.ofReal_of_nonpos (by linarith : b - b' ≤ 0), abs_of_nonpos (by linarith)]
              simp
            · rw [ENNReal.ofReal_of_nonpos (by linarith : b' - b ≤ 0), abs_of_nonneg (by linarith)]
              simp
          rw [e1, e2]
  have := ENNReal.toReal_mono (by simp) hle
  rwa [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)] at this

lemma vol_symmDiff_le' (a b a' b' : ℝ) :
    (volume (symmDiff (Set.Icc a b) (Set.Icc a' b'))).toReal ≤ |b - a| + |b' - a'| := by
  have hle : volume (symmDiff (Set.Icc a b) (Set.Icc a' b')) ≤
      ENNReal.ofReal |b - a| + ENNReal.ofReal |b' - a'| := by
    calc volume (symmDiff (Set.Icc a b) (Set.Icc a' b'))
        ≤ volume (Set.Icc a b ∪ Set.Icc a' b') := measure_mono (symmDiff_le_sup)
      _ ≤ volume (Set.Icc a b) + volume (Set.Icc a' b') := measure_union_le _ _
      _ = ENNReal.ofReal (b - a) + ENNReal.ofReal (b' - a') := by simp [Real.volume_Icc]
      _ ≤ _ := add_le_add (ENNReal.ofReal_le_ofReal (le_abs_self _))
            (ENNReal.ofReal_le_ofReal (le_abs_self _))
  have := ENNReal.toReal_mono (by simp) hle
  rwa [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal (abs_nonneg _)] at this

lemma ite_abs_le (p q : Prop) [Decidable p] [Decidable q] (u v : ℝ) (h : (p ↔ q) ∨ v = 0) :
    |(if p then u else 0) - (if q then v else 0)| ≤ |u - v| := by
  rcases h with h | h
  · by_cases hp : p
    · have hq : q := h.mp hp
      simp [hp, hq]
    · have hq : ¬ q := fun hq => hp (h.mpr hq)
      simp [hp, hq]
  · subst h
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

end helpers

end MultiLayerCake.LongKnives

open MultiLayerCake.LongKnives MeasureTheory Filter Topology

theorem solution {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (𝔓 : Procedure G) (h : Fin m → G) (hh : Function.Injective h)
    (x : ℕ → V G → ℝ) (xInf : V G → ℝ) (hx : ∀ t, x t ∈ chessboard G)
    (hxInf : xInf ∈ chessboard G) (hlim : Filter.Tendsto x Filter.atTop (nhds xInf)) :
    Converges (fun t => encode 𝔓 h (x t)) (encode 𝔓 h xInf) := by
  classical
  have hcoord : ∀ v, Tendsto (fun t => x t v) atTop (𝓝 (xInf v)) := fun v =>
    (continuous_apply v).continuousAt.tendsto.comp hlim
  -- eventually the support contains that of xInf
  have hev : ∀ᶠ t in atTop, SS xInf ⊆ SS (x t) := by
    have : ∀ᶠ t in atTop, ∀ v, xInf v ≠ 0 → x t v ≠ 0 := by
      rw [eventually_all]
      intro v
      by_cases hv : xInf v = 0
      · exact Eventually.of_forall (fun t h => absurd hv h)
      · exact ((hcoord v).eventually_ne hv).mono fun t ht _ => ht
    filter_upwards [this] with t ht v hv
    simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ht v hv
  -- columns of the support
  let cols : Set G := {c | ∃ v ∈ SS xInf, v.2 = c}
  have hr : ∀ t, SS xInf ⊆ SS (x t) → ∀ c ∈ cols, rr 𝔓 (x t) c = rr 𝔓 xInf c := by
    intro t hsub c ⟨v, hv, hvc⟩
    subst hvc
    rw [rr_spec 𝔓 (hx t) (hsub hv), rr_spec 𝔓 hxInf hv]
  have hlen0 : ∀ c ∉ cols, lenf 𝔓 xInf c = 0 := by
    intro c hc
    by_contra hne
    exact hc ⟨(rr 𝔓 xInf c, c), by simp [SS, lenf] at hne ⊢; exact hne, rfl⟩
  -- small error term
  have hε : Tendsto (fun t => ∑ v : V G, if xInf v = 0 then |x t v| else 0) atTop (𝓝 0) := by
    have : (0 : ℝ) = ∑ v : V G, (0 : ℝ) := by simp
    rw [this]
    apply tendsto_finset_sum
    intro v _
    by_cases hv : xInf v = 0
    · have := (hcoord v).abs
      simpa [hv] using this
    ·
      exact tendsto_const_nhds.congr (fun t => by simp [hv])
  have hlenT : ∀ c, Tendsto (fun t => lenf 𝔓 (x t) c) atTop (𝓝 (lenf 𝔓 xInf c)) := by
    intro c
    by_cases hc : c ∈ cols
    · have : (fun t => lenf 𝔓 (x t) c) =ᶠ[atTop] fun t => x t (rr 𝔓 xInf c, c) := by
        filter_upwards [hev] with t ht
        simp only [lenf]
        rw [hr t ht c hc]
      exact Tendsto.congr' this.symm (hcoord _) |>.congr' (by exact Eventually.of_forall fun _ => rfl)
    · rw [hlen0 c hc]
      apply squeeze_zero_norm (a := fun t => ∑ v : V G, if xInf v = 0 then |x t v| else 0) _ hε
      intro t
      rw [Real.norm_eq_abs]
      have hv0 : xInf (rr 𝔓 (x t) c, c) = 0 := by
        by_contra hne
        exact hc ⟨(rr 𝔓 (x t) c, c), by simp [SS]; exact hne, rfl⟩
      calc |lenf 𝔓 (x t) c| = if xInf (rr 𝔓 (x t) c, c) = 0 then |x t (rr 𝔓 (x t) c, c)| else 0 := by
            simp [lenf, hv0]
        _ ≤ _ := Finset.single_le_sum (f := fun v : V G => if xInf v = 0 then |x t v| else 0)
            (fun v _ => by split_ifs <;> simp) (Finset.mem_univ (rr 𝔓 (x t) c, c))
  set D : ℕ → ℝ := fun t => ∑ c : G, |lenf 𝔓 (x t) c - lenf 𝔓 xInf c| with hD
  have hDt : Tendsto D atTop (𝓝 0) := by
    have : (0 : ℝ) = ∑ c : G, (0 : ℝ) := by simp
    rw [this]
    apply tendsto_finset_sum
    intro c _
    have := ((hlenT c).sub_const (lenf 𝔓 xInf c)).abs
    simpa using this
  -- pointwise bounds
  have hbound : ∀ t, SS xInf ⊆ SS (x t) → ∀ c : G,
      (volume (symmDiff (Set.Icc (lof 𝔓 (x t) c) (hif 𝔓 (x t) c))
        (Set.Icc (lof 𝔓 xInf c) (hif 𝔓 xInf c)))).toReal ≤ 2 * D t := by
    intro t ht c
    have hDnn : ∀ c, |lenf 𝔓 (x t) c - lenf 𝔓 xInf c| ≤ D t := fun c' =>
      Finset.single_le_sum (f := fun c => |lenf 𝔓 (x t) c - lenf 𝔓 xInf c|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c')
    by_cases hc : c ∈ cols
    · have key : ∀ (P : (G → Fin (2 * Fintype.card G - 1)) → G → G → Prop) [∀ r c c', Decidable (P r c c')],
          (∀ c' ∈ cols, P (rr 𝔓 (x t)) c c' ↔ P (rr 𝔓 xInf) c c') →
          |(∑ c' ∈ Finset.univ.filter (fun c' => P (rr 𝔓 (x t)) c c'), lenf 𝔓 (x t) c')
            - ∑ c' ∈ Finset.univ.filter (fun c' => P (rr 𝔓 xInf) c c'), lenf 𝔓 xInf c'| ≤ D t := by
        intro P _ hP
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        apply Finset.sum_le_sum
        intro c' _
        refine (ite_abs_le _ _ _ _ ?_)
        by_cases hc' : c' ∈ cols
        · exact Or.inl (hP c' hc')
        · exact Or.inr (hlen0 c' hc')
      have h1 : |lof 𝔓 (x t) c - lof 𝔓 xInf c| ≤ D t := by
        unfold lof
        exact key (fun r c c' => r c' < r c) (fun c' hc' => by rw [hr t ht c' hc', hr t ht c hc])
      have h2 : |hif 𝔓 (x t) c - hif 𝔓 xInf c| ≤ D t := by
        unfold hif
        exact key (fun r c c' => r c' ≤ r c) (fun c' hc' => by rw [hr t ht c' hc', hr t ht c hc])
      have := vol_symmDiff_le (lof 𝔓 (x t) c) (hif 𝔓 (x t) c) (lof 𝔓 xInf c) (hif 𝔓 xInf c)
      linarith
    · have := vol_symmDiff_le' (lof 𝔓 (x t) c) (hif 𝔓 (x t) c) (lof 𝔓 xInf c) (hif 𝔓 xInf c)
      rw [hif_sub_lof 𝔓 (hx t), hif_sub_lof 𝔓 hxInf, hlen0 c hc,
        abs_of_nonneg (lenf_nonneg 𝔓 (hx t) c)] at this
      have h3 := hDnn c
      rw [hlen0 c hc, sub_zero, abs_of_nonneg (lenf_nonneg 𝔓 (hx t) c)] at h3
      have : 0 ≤ D t := (abs_nonneg _).trans (hDnn c)
      simp at *
      linarith
  intro g
  have hg : Tendsto (fun t => (m : ℝ) * (2 * D t)) atTop (𝓝 0) := by
    simpa using (hDt.const_mul 2).const_mul (m : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun t => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    ?_ hg
  filter_upwards [hev] with t ht
  unfold pdist
  simp only [encode_eq]
  calc _ ≤ ∑ _ℓ : Fin m, 2 * D t := Finset.sum_le_sum fun ℓ _ => hbound t ht _
    _ = _ := by simp

