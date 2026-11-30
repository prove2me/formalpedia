-- Prove2me | solution 1 for IDPDilation.idp_union
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:28.83233+00:00
-- url     : https://prove2.me/submissions/be6c9b2d-4d6c-41d9-b924-6bb0d1b7080a

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions
open scoped Pointwise
namespace FourBlockIP.FPT.L4
open FourBlockIP.FPT
lemma ereal_le_of_forall_pos {a : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((c + ε : ℝ) : EReal)) : a ≤ (c : EReal) := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro z hz
  have hz' : c < z := EReal.coe_lt_coe_iff.mp hz
  have := h (z - c) (by linarith)
  simpa using this
lemma le_of_forall_real_ge {F H : EReal} (h : ∀ s : ℝ, H ≤ (s : EReal) → F ≤ (s : EReal)) :
    F ≤ H := by
  induction H using EReal.rec with
  | bot =>
    rw [← EReal.le_of_forall_lt_iff_le]
    intro z _
    exact h z bot_le
  | coe c => exact h c le_rfl
  | top => exact le_top
lemma castVec_injective {m : ℕ} : Function.Injective (castVec : (Fin m → ℤ) → (Fin m → ℝ)) := by
  intro x y hxy
  funext i
  have := congrFun hxy i
  simp only [castVec] at this
  exact_mod_cast this
lemma le_wsum {κ : Type*} [Fintype κ] (wt val : κ → ℝ) (hw : ∀ k, 0 ≤ wt k)
    (h1 : ∑ k, wt k = 1) (H : EReal) (hH : ∀ k, 0 < wt k → H ≤ (val k : EReal)) :
    H ≤ ((∑ k, wt k * val k : ℝ) : EReal) := by
  classical
  set T := Finset.univ.filter (fun k => 0 < wt k) with hT
  have hne : T.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∀ k, wt k = 0 := by
      intro k
      by_contra hk
      have : k ∈ T := by
        rw [hT, Finset.mem_filter]; exact ⟨Finset.mem_univ _, lt_of_le_of_ne (hw k) (Ne.symm hk)⟩
      rw [hemp] at this; simp at this
    simp [this] at h1
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image T val hne
  have hk0' : 0 < wt k0 := (Finset.mem_filter.mp hk0).2
  refine le_trans (hH k0 hk0') ?_
  rw [EReal.coe_le_coe_iff]
  calc val k0 = ∑ k, wt k * val k0 := by rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ k, wt k * val k := by
      apply Finset.sum_le_sum
      intro k _
      rcases (hw k).lt_or_eq with hk | hk
      · exact mul_le_mul_of_nonneg_left (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
          (hw k)
      · rw [← hk]; simp
section Ext
variable {m : ℕ}
def Ep (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) : Set ((Fin m → ℝ) × ℝ) :=
  {q | ∃ z ∈ S, q.1 = castVec z ∧ h z ≤ (q.2 : EReal)}
noncomputable def Fext (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) (y : Fin m → ℝ) : EReal :=
  sInf ((fun s : ℝ => (s : EReal)) '' {s | (y, s) ∈ convexHull ℝ (Ep S h)})
def MultiIneq (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) : Prop :=
  ∀ (ι : Type) [Fintype ι] (w : ι → ℝ) (z : ι → Fin m → ℤ) (t : ι → ℝ) (z0 : Fin m → ℤ),
    (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → (∀ i, z i ∈ S) → (∀ i, h (z i) ≤ (t i : EReal)) → z0 ∈ S →
    ∑ i, w i • castVec (z i) = castVec z0 → h z0 ≤ ((∑ i, w i * t i : ℝ) : EReal)
lemma hull_up {S : Set (Fin m → ℤ)} {h : (Fin m → ℤ) → EReal} {y : Fin m → ℝ} {s s' : ℝ}
    (hs : (y, s) ∈ convexHull ℝ (Ep S h)) (hss : s ≤ s') : (y, s') ∈ convexHull ℝ (Ep S h) := by
  obtain ⟨ι, _, w, q, hw0, hw1, hq, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hs
  refine mem_convexHull_of_exists_fintype w (fun i => q i + ((0 : Fin m → ℝ), s' - s)) hw0 hw1 ?_ ?_
  · intro i
    obtain ⟨z, hz, h1, h2⟩ := hq i
    refine ⟨z, hz, by simpa using h1, ?_⟩
    refine le_trans h2 ?_
    simp only [Prod.snd_add]
    exact_mod_cast (by linarith : (q i).2 ≤ (q i).2 + (s' - s))
  · simp only [smul_add, Finset.sum_add_distrib, hsum, ← Finset.sum_smul, hw1, one_smul]
    ext <;> simp
lemma Fext_le_iff {S : Set (Fin m → ℤ)} {h : (Fin m → ℤ) → EReal} (y : Fin m → ℝ) (t : ℝ) :
    Fext S h y ≤ (t : EReal) ↔ ∀ ε : ℝ, 0 < ε → (y, t + ε) ∈ convexHull ℝ (Ep S h) := by
  constructor
  · intro hF ε hε
    have hlt : Fext S h y < ((t + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hF (EReal.coe_lt_coe_iff.mpr (by linarith))
    unfold Fext at hlt
    obtain ⟨v, ⟨s, hs, rfl⟩, hv⟩ := sInf_lt_iff.mp hlt
    exact hull_up hs (le_of_lt (EReal.coe_lt_coe_iff.mp hv))
  · intro H
    apply ereal_le_of_forall_pos
    intro ε hε
    exact sInf_le ⟨t + ε, H ε hε, rfl⟩
theorem ext_of_multi (S : Set (Fin m → ℤ)) (h : (Fin m → ℤ) → EReal) (hM : MultiIneq S h) :
    ConvexExtensibleOnExt h S := by
  refine ⟨Fext S h, ?_, ?_⟩
  · intro q1 hq1 q2 hq2 a b ha hb hab
    simp only [Set.mem_setOf_eq] at hq1 hq2 ⊢
    have e1 := (Fext_le_iff _ _).mp hq1
    have e2 := (Fext_le_iff _ _).mp hq2
    rw [show (a • q1 + b • q2).1 = a • q1.1 + b • q2.1 from rfl,
      show (a • q1 + b • q2).2 = a * q1.2 + b * q2.2 from rfl]
    rw [Fext_le_iff]
    intro ε hε
    have := (convex_convexHull ℝ (Ep S h)) (e1 ε hε) (e2 ε hε) ha hb hab
    convert this using 1
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (-ε) * hab
  · intro z hz
    apply le_antisymm
    · apply le_of_forall_real_ge
      intro s hs
      exact sInf_le ⟨s, subset_convexHull ℝ _ ⟨z, hz, rfl, hs⟩, rfl⟩
    · apply le_sInf
      rintro v ⟨s, hs, rfl⟩
      obtain ⟨ι, _, w, q, hw0, hw1, hq, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hs
      choose zz hzz hz1 hz2 using hq
      have h1 : ∑ i, w i • castVec (zz i) = castVec z := by
        have := congrArg Prod.fst hsum
        simp only [Prod.fst_sum, Prod.smul_fst] at this
        rw [← this]
        exact Finset.sum_congr rfl (fun i _ => by rw [hz1 i])
      have h2 : ∑ i, w i * (q i).2 = s := by
        have := congrArg Prod.snd hsum
        simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using this
      have := hM ι w zz (fun i => (q i).2) z hw0 hw1 hzz hz2 hz h1
      rwa [h2] at this
end Ext
section Line
variable {m : ℕ}
def TwoPoint (h : (Fin m → ℤ) → EReal) : Prop :=
  ∀ zA zB z0 : Fin m → ℤ, ∀ a : ℝ, 0 < a → a < 1 →
    castVec z0 = a • castVec zA + (1 - a) • castVec zB →
    ∀ tA tB : ℝ, h zA ≤ (tA : EReal) → h zB ≤ (tB : EReal) →
      h z0 ≤ ((a * tA + (1 - a) * tB : ℝ) : EReal)
lemma split3 (w s : ℝ) : w = (if s = 0 then w else 0) + (if s < 0 then w else 0) +
    (if 0 < s then w else 0) := by
  rcases lt_trichotomy s 0 with h | h | h
  · simp [h, h.ne, not_lt.mpr h.le]
  · simp [h]
  · simp [h, h.ne', not_lt.mpr h.le]
lemma split_ws (w s : ℝ) : w * s = (if 0 < s then w * s else 0) - (if s < 0 then w * -s else 0) := by
  rcases lt_trichotomy s 0 with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]
lemma pair_row {ι : Type} [Fintype ι] (a : ℝ) (w s : ι → ℝ) (si P : ℝ) :
    ∑ j, (if 0 < s j then a * w j * (s j - si) / P else 0) =
      (a * ∑ j, (if 0 < s j then w j * s j else 0) +
        a * (-si) * ∑ j, (if 0 < s j then w j else 0)) / P := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring
lemma pair_val {ι : Type} [Fintype ι] (a ti : ℝ) (w s t : ι → ℝ) (si P : ℝ) :
    ∑ j, (if 0 < s j then a * w j * (s j * ti - si * t j) / P else 0) =
      (a * ti * ∑ j, (if 0 < s j then w j * s j else 0) +
        a * (-si) * ∑ j, (if 0 < s j then w j * t j else 0)) / P := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> ring
theorem multi_of_two (h : (Fin m → ℤ) → EReal) (L : AffineSubspace ℝ (Fin m → ℝ))
    (hL : Module.finrank ℝ L.direction = 1) (h2 : TwoPoint h) :
    MultiIneq {z | castVec z ∈ L} h := by
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.mp hL
  intro ι _ w z t z0 hw0 hw1 hz ht hz0 hsum
  classical
  set V : Fin m → ℝ := (v : Fin m → ℝ) with hVdef
  have hV : V ≠ 0 := by
    intro h0; apply hv0; exact Subtype.ext h0
  have hs : ∀ i, ∃ c : ℝ, castVec (z i) = castVec z0 + c • V := by
    intro i
    have hd : castVec (z i) -ᵥ castVec z0 ∈ L.direction :=
      AffineSubspace.vsub_mem_direction (hz i) hz0
    obtain ⟨c, hc⟩ := hv ⟨_, hd⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simp only [SetLike.val_smul, vsub_eq_sub] at this
    rw [hVdef, this]; abel
  choose s hs using hs
  have hws : ∑ i, w i * s i = 0 := by
    have e : ∑ i, w i • castVec (z i) = castVec z0 + (∑ i, w i * s i) • V := by
      simp_rw [hs, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul, smul_smul,
        ← Finset.sum_smul]
    rw [hsum] at e
    have h0 : (∑ i, w i * s i) • V = 0 := by
      have := congrArg (fun x => x - castVec z0) e
      simpa using this.symm
    rcases smul_eq_zero.mp h0 with h' | h'
    · exact h'
    · exact absurd h' hV
  set H := h z0 with hH
  have hpair : ∀ i j, s i < 0 → 0 < s j →
      H ≤ ((s j / (s j - s i) * t i + (1 - s j / (s j - s i)) * t j : ℝ) : EReal) := by
    intro i j hi hj
    have hd : 0 < s j - s i := by linarith
    apply h2 (z i) (z j) z0 (s j / (s j - s i)) (div_pos hj hd)
      ((div_lt_one hd).mpr (by linarith)) _ (t i) (t j) (ht i) (ht j)
    rw [hs i, hs j]
    have key : s j / (s j - s i) * s i + (1 - s j / (s j - s i)) * s j = 0 := by
      field_simp; ring
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(V k)) * key
  have hsingle : ∀ i, s i = 0 → H ≤ (t i : EReal) := by
    intro i hi
    have : z i = z0 := castVec_injective (by rw [hs i, hi, zero_smul, add_zero])
    rw [hH, ← this]; exact ht i
  set P : ℝ := ∑ j, (if 0 < s j then w j * s j else 0) with hP
  have hN : ∑ i, (if s i < 0 then w i * -s i else 0) = P := by
    have : ∑ i, w i * s i = P - ∑ i, (if s i < 0 then w i * -s i else 0) := by
      rw [hP, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => split_ws (w i) (s i))
    linarith
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun j _ => by
    split_ifs with hj
    · exact mul_nonneg (hw0 j) hj.le
    · exact le_refl _)
  let pw : ι → ι → ℝ := fun i j =>
    if s i < 0 ∧ 0 < s j then w i * w j * (s j - s i) / P else 0
  let pv : ι → ι → ℝ := fun i j => s j / (s j - s i) * t i + (1 - s j / (s j - s i)) * t j
  let sw : ι → ℝ := fun i => if s i = 0 then w i else 0
  let wt : ι ⊕ (ι × ι) → ℝ := fun k => match k with
    | .inl i => sw i
    | .inr p => pw p.1 p.2
  let vl : ι ⊕ (ι × ι) → ℝ := fun k => match k with
    | .inl i => t i
    | .inr p => pv p.1 p.2
  have hpwv : ∀ i j, pw i j * pv i j =
      if s i < 0 ∧ 0 < s j then w i * w j * (s j * t i - s i * t j) / P else 0 := by
    intro i j
    simp only [pw, pv]
    split_ifs with hc
    · have hd : s j - s i ≠ 0 := by linarith [hc.1, hc.2]
      field_simp
      ring
    · simp
  have hpair_sum : ∀ F : ι → ι → ℝ, (∑ p : ι × ι, (if s p.1 < 0 ∧ 0 < s p.2 then F p.1 p.2 else 0))
      = ∑ i, ∑ j, (if s i < 0 then (if 0 < s j then F i j else 0) else 0) := by
    intro F
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    by_cases h1 : s i < 0 <;> by_cases h2 : 0 < s j <;> simp [h1, h2]
  have hsplit : ∀ i, w i = sw i + (if s i < 0 then w i else 0) + (if 0 < s i then w i else 0) :=
    fun i => split3 (w i) (s i)
  have hsplitT : ∀ i, w i * t i = sw i * t i + (if s i < 0 then w i * t i else 0) +
      (if 0 < s i then w i * t i else 0) := by
    intro i; simp only [sw]
    rcases lt_trichotomy (s i) 0 with h' | h' | h'
    · simp [h', h'.ne, not_lt.mpr h'.le]
    · simp [h']
    · simp [h', h'.ne', not_lt.mpr h'.le]
  rcases hP0.lt_or_eq with hPpos | hPz
  · 
    have hW1 : ∑ k, wt k = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [wt, pw]
      rw [hpair_sum (fun i j => w i * w j * (s j - s i) / P)]
      have : ∀ i, (∑ j, (if s i < 0 then (if 0 < s j then w i * w j * (s j - s i) / P else 0) else 0))
          = (if s i < 0 then w i else 0) +
            (if s i < 0 then w i * -s i else 0) * (∑ j, if 0 < s j then w j else 0) / P := by
        intro i
        split_ifs with hi
        · rw [pair_row (w i) w s (s i) P, ← hP]
          field_simp
        · simp
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, hN, mul_div_cancel_left₀ _ hPpos.ne']
      rw [← hw1, ← add_assoc]
      rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hWV : ∑ k, wt k * vl k = ∑ i, w i * t i := by
      rw [Fintype.sum_sum_type]
      simp only [wt, vl]
      have hpwv' : ∑ p : ι × ι, pw p.1 p.2 * pv p.1 p.2 = ∑ p : ι × ι,
          (if s p.1 < 0 ∧ 0 < s p.2 then w p.1 * w p.2 * (s p.2 * t p.1 - s p.1 * t p.2) / P
            else 0) := Finset.sum_congr rfl (fun p _ => hpwv p.1 p.2)
      rw [hpwv']
      rw [hpair_sum (fun i j => w i * w j * (s j * t i - s i * t j) / P)]
      have : ∀ i, (∑ j, (if s i < 0 then (if 0 < s j then w i * w j * (s j * t i - s i * t j) / P
          else 0) else 0)) = (if s i < 0 then w i * t i else 0) +
            (if s i < 0 then w i * -s i else 0) * (∑ j, if 0 < s j then w j * t j else 0) / P := by
        intro i
        split_ifs with hi
        · rw [pair_val (w i) (t i) w s t (s i) P, ← hP]
          field_simp
        · simp
      rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.sum_mul, hN, mul_div_cancel_left₀ _ hPpos.ne']
      rw [← add_assoc]
      rw [Finset.sum_congr rfl (fun i _ => hsplitT i)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [← hWV]
    apply le_wsum wt vl _ hW1 H
    · intro k hk
      match k with
      | .inl i =>
        simp only [wt, vl, sw] at hk ⊢
        split_ifs at hk with hi
        · exact hsingle i hi
        · exact absurd hk (lt_irrefl 0)
      | .inr (i, j) =>
        simp only [wt, vl, pw, pv] at hk ⊢
        split_ifs at hk with hc
        · exact hpair i j hc.1 hc.2
        · exact absurd hk (lt_irrefl 0)
    · intro k
      match k with
      | .inl i => simp only [wt, sw]; split_ifs <;> simp [hw0 i]
      | .inr (i, j) =>
        simp only [wt, pw]
        split_ifs with hc
        · exact div_nonneg (mul_nonneg (mul_nonneg (hw0 i) (hw0 j)) (by linarith [hc.1, hc.2]))
            hPpos.le
        · exact le_refl _
  · 
    have hpos0 : ∀ j, 0 < s j → w j = 0 := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        split_ifs with hj
        · exact mul_nonneg (hw0 j) hj.le
        · exact le_refl (0:ℝ))).mp hPz.symm j (Finset.mem_univ _)
      rw [if_pos hj] at this
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' hj.ne'
    have hneg0 : ∀ j, s j < 0 → w j = 0 := by
      intro j hj
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        split_ifs with hj
        · exact mul_nonneg (hw0 j) (by linarith)
        · exact le_refl (0:ℝ))).mp (hN.trans hPz.symm) j (Finset.mem_univ _)
      rw [if_pos hj] at this
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' (by linarith)
    have hsw : ∀ i, sw i = w i := by
      intro i; simp only [sw]; split_ifs with hi
      · rfl
      · rcases lt_or_gt_of_ne hi with h' | h'
        · exact (hneg0 i h').symm
        · exact (hpos0 i h').symm
    have := le_wsum sw t (fun i => by rw [hsw]; exact hw0 i)
      (by simp_rw [hsw]; exact hw1) H (fun i hi => by
        simp only [sw] at hi
        split_ifs at hi with h0
        · exact hsingle i h0
        · exact absurd hi (lt_irrefl 0))
    simpa [hsw] using this
end Line
section EvalLemmas
variable {n : ℕ}
lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ((∑ i ∈ s, c i : ℝ) : EReal) = ∑ i ∈ s, (c i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
lemma sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal) (h : ∀ i ∈ s, g i ≠ ⊥) :
    ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨h a (by simp), ih (fun i hi => h i (by simp [hi]))⟩
lemma coord_ne_top (f : SepConvexExt n) (x : Fin n → ℝ) (hx : f.eval x ≠ ⊤) (j : Fin n) :
    f.coord j (x j) ≠ ⊤ := by
  intro htop; apply hx
  unfold SepConvexExt.eval
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), htop]
  exact EReal.top_add_of_ne_bot (sum_ne_bot _ _ (fun i _ => f.no_bot i _))
lemma coord_eq_real (f : SepConvexExt n) (x : Fin n → ℝ) (hx : f.eval x ≠ ⊤) (j : Fin n) :
    f.coord j (x j) = (((f.coord j (x j)).toReal : ℝ) : EReal) :=
  (EReal.coe_toReal (coord_ne_top f x hx j) (f.no_bot j _)).symm
lemma eval_eq_real (f : SepConvexExt n) (x : Fin n → ℝ) (hx : f.eval x ≠ ⊤) :
    f.eval x = ((∑ j, (f.coord j (x j)).toReal : ℝ) : EReal) := by
  rw [ereal_coe_sum]; unfold SepConvexExt.eval
  exact Finset.sum_congr rfl (fun j _ => coord_eq_real f x hx j)
lemma eval_le (f : SepConvexExt n) (x : Fin n → ℝ) (c : Fin n → ℝ)
    (h : ∀ j, f.coord j (x j) ≤ (c j : EReal)) : f.eval x ≤ ((∑ j, c j : ℝ) : EReal) := by
  rw [ereal_coe_sum]; unfold SepConvexExt.eval
  exact Finset.sum_le_sum (fun j _ => h j)
lemma coord_convex (f : SepConvexExt n) (j : Fin n) (u v α β θ : ℝ)
    (hu : f.coord j u ≤ (α : EReal)) (hv : f.coord j v ≤ (β : EReal)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    f.coord j (u + θ * (v - u)) ≤ (((1 - θ) * α + θ * β : ℝ) : EReal) := by
  have := f.convex_epi j (show (u, α) ∈ {q : ℝ × ℝ | f.coord j q.1 ≤ (q.2 : EReal)} from hu)
    (show (v, β) ∈ {q : ℝ × ℝ | f.coord j q.1 ≤ (q.2 : EReal)} from hv) (sub_nonneg.mpr hθ1) hθ0
    (by ring)
  have e1 : ((1 - θ) • (u, α) + θ • (v, β) : ℝ × ℝ) = (u + θ * (v - u), (1 - θ) * α + θ * β) := by
    ext <;> simp <;> ring
  rw [e1] at this
  exact this
end EvalLemmas
section IDP
variable {m n : ℕ}
def mv (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) : Fin m → ℤ := fun i => ∑ j, A i j * x j
def Pb (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧ (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b}
lemma mem_smul_Pb (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {c : ℝ} (hc : 0 < c)
    (v : Fin n → ℝ) :
    v ∈ c • Pb A b ↔ (∀ j, 0 ≤ v j) ∧ ∀ i, ∑ j, (A i j : ℝ) * v j = c * b i := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
  simp only [Pb, Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, funext_iff, castVec]
  have e : ∀ i, ∑ j, (A i j : ℝ) * (c⁻¹ * v j) = c⁻¹ * ∑ j, (A i j : ℝ) * v j := by
    intro i; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  simp only [e]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun i => ?_⟩
    · exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc)).mp (h1 j)
    · have := h2 i; field_simp at this; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => mul_nonneg (inv_nonneg.mpr hc.le) (h1 j), fun i => ?_⟩
    rw [h2 i]; field_simp
lemma mem_smul_Pb_int (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) {c : ℕ} (hc : 0 < c)
    (x : Fin n → ℤ) :
    castVec x ∈ (c : ℝ) • Pb A b ↔ (∀ j, 0 ≤ x j) ∧ mv A x = (c : ℤ) • b := by
  rw [mem_smul_Pb A b (by exact_mod_cast hc)]
  simp only [castVec, Int.cast_nonneg, mv, funext_iff, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => by exact_mod_cast h1 j, fun i => by have := h2 i; exact_mod_cast this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun j => by exact_mod_cast h1 j, fun i => by have := h2 i; exact_mod_cast this⟩
def sgn (y : Fin n → ℤ) (j : Fin n) : ℤ := if 0 ≤ y j then 1 else -1
def invertSet (A : Matrix (Fin m) (Fin n) ℤ) (T : Finset (Fin n)) : Matrix (Fin m) (Fin n) ℤ :=
  fun a c => if c ∈ T then -A a c else A a c
lemma invertSet_mem {cls : MatrixClass} (hcls : ClosedUnderInvertingColumns cls)
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (T : Finset (Fin n)) :
    (⟨m, n, invertSet A T⟩ : SizedMatrix) ∈ cls := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have : invertSet A ∅ = A := by funext a c; simp [invertSet]
    rw [this]; exact hA
  | @insert j T hj ih =>
    have : invertSet A (insert j T) = invertColumn (invertSet A T) j := by
      funext a c; simp only [invertSet, invertColumn, Finset.mem_insert]
      by_cases hc : c = j
      · subst hc; simp [hj]
      · simp [hc]
    rw [this]; exact hcls _ _ _ ih j
lemma obs5 {cls : MatrixClass} {M : ℕ} (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) (hM : 0 < M) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (k : ℕ) (hk : 0 < k) (b : Fin m → ℤ)
    (y : Fin n → ℤ) (hy : mv A y = ((k * M : ℕ) : ℤ) • b) :
    ∃ w : Fin k → Fin n → ℤ, (∀ i j, 0 ≤ w i j) ∧ (∀ j, ∑ i, w i j = |y j|) ∧
      ∀ i, mv A (fun j => sgn y j * w i j) = (M : ℤ) • b := by
  classical
  set T := Finset.univ.filter (fun j => y j < 0) with hT
  set A' := invertSet A T with hA'def
  have hA' := invertSet_mem hcls A hA T
  have hA'j : ∀ a j, A' a j = sgn y j * A a j := by
    intro a j
    simp only [hA'def, invertSet, sgn, hT, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : y j < 0
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  have habs : ∀ j, sgn y j * |y j| = y j := by
    intro j; simp only [sgn]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]
  have hmv : ∀ x : Fin n → ℤ, mv A' x = mv A (fun j => sgn y j * x j) := by
    intro x; funext a; simp only [mv, hA'j]; exact Finset.sum_congr rfl (fun j _ => by ring)
  have hy' : mv A' (fun j => |y j|) = ((k * M : ℕ) : ℤ) • b := by
    rw [hmv]; simp only [habs]; exact hy
  have hkM : 0 < k * M := Nat.mul_pos hk hM
  have hmem : castVec (fun j => |y j|) ∈ (k : ℝ) • ((M : ℝ) • Pb A' b) := by
    rw [smul_smul, show ((k : ℝ) * (M : ℝ)) = ((k * M : ℕ) : ℝ) by push_cast; ring]
    rw [mem_smul_Pb_int A' b hkM]
    exact ⟨fun j => abs_nonneg _, hy'⟩
  obtain ⟨xs, hxs, hsum⟩ := hIDP m n A' hA' b k _ hmem
  refine ⟨xs, ?_, ?_, ?_⟩
  · intro i j; exact ((mem_smul_Pb_int A' b hM (xs i)).mp (hxs i)).1 j
  · intro j
    have := congrFun hsum j
    simp only [Finset.sum_apply] at this
    exact this.symm
  · intro i; rw [← hmv]; exact ((mem_smul_Pb_int A' b hM (xs i)).mp (hxs i)).2
end IDP
section Two
variable {m n : ℕ}
lemma sum_sub_le {K p : ℕ} (e : Fin p → Fin K) (he : Function.Injective e) (g : Fin K → ℤ)
    (hg : ∀ i, 0 ≤ g i) : ∑ s, g (e s) ≤ ∑ i, g i := by
  classical
  have : ∑ s, g (e s) = ∑ i ∈ Finset.univ.map ⟨e, he⟩, g i := by rw [Finset.sum_map]; rfl
  rw [this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)
theorem twoPoint_of_IDP {cls : MatrixClass} {M : ℕ} (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {A : Matrix (Fin m) (Fin n) ℤ}
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (f : SepConvexExt n) (r : Fin m → ℤ) :
    TwoPoint (valueFn A f r M) := by
  classical
  intro zA zB z0 a ha0 ha1 hz tA tB hAt hBt
  have triv : valueFn A f r M z0 ≤ (tA : EReal) → valueFn A f r M z0 ≤ (tB : EReal) →
      valueFn A f r M z0 ≤ ((a * tA + (1 - a) * tB : ℝ) : EReal) := by
    intro h1 h2
    rcases le_total tA tB with h | h
    · refine le_trans h1 (EReal.coe_le_coe_iff.mpr ?_); nlinarith
    · refine le_trans h2 (EReal.coe_le_coe_iff.mpr ?_); nlinarith
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · have hc : ∀ z, valueFn A f r M z = valueFn A f r M 0 := by
      intro z; subst hM0; simp [valueFn]
    exact triv (by rw [hc, ← hc zA]; exact hAt) (by rw [hc, ← hc zB]; exact hBt)
  by_cases hAB : zA = zB
  · subst hAB
    have : z0 = zA := castVec_injective (by rw [hz, ← add_smul]; simp)
    subst this; exact triv hAt hBt
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hAB
  have hzi : ∀ i, (z0 i : ℝ) = a * zA i + (1 - a) * zB i := by
    intro i; have := congrFun hz i; simpa [castVec] using this
  set d : Fin m → ℤ := fun i => zB i - zA i with hd
  set e : Fin m → ℤ := fun i => z0 i - zA i with he
  have hde : ∀ i, (e i : ℝ) = (1 - a) * d i := by
    intro i; simp only [he, hd]; push_cast; linarith [hzi i]
  have hd0 : d i0 ≠ 0 := by simp only [hd]; omega
  set q : ℚ := (e i0 : ℚ) / (d i0 : ℚ) with hqdef
  have hq : (q : ℝ) = 1 - a := by
    rw [hqdef]; push_cast
    rw [div_eq_iff (by exact_mod_cast hd0)]; linarith [hde i0]
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by rw [hq]; linarith
    exact_mod_cast this
  have hq1 : q < 1 := by
    have : (q : ℝ) < 1 := by rw [hq]; linarith
    exact_mod_cast this
  have hqi : ∀ i, q * (d i : ℚ) = (e i : ℚ) := by
    intro i
    have : ((q * (d i : ℚ) : ℚ) : ℝ) = ((e i : ℚ) : ℝ) := by
      push_cast; rw [hq]; linarith [hde i]
    exact_mod_cast this
  set K : ℕ := q.den with hK
  set Pn : ℤ := q.num with hPn
  have hKpos : 0 < K := q.den_pos
  have hnum : ∀ i, Pn * d i = (K : ℤ) * e i := by
    intro i
    have h1 : (Pn : ℚ) * d i = (K : ℚ) * e i := by
      rw [hPn, hK, ← Rat.mul_den_eq_num, ← hqi i]; ring
    exact_mod_cast h1
  have hcop : IsCoprime (K : ℤ) Pn := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [hK, hPn] using q.reduced.symm
  have hdvd : ∀ i, (K : ℤ) ∣ d i := fun i =>
    IsCoprime.dvd_of_dvd_mul_left hcop ⟨e i, by rw [hnum i]⟩
  set bv : Fin m → ℤ := fun i => d i / K with hbv
  have hdb : ∀ i, d i = (K : ℤ) * bv i := fun i => (Int.mul_ediv_cancel' (hdvd i)).symm
  have heb : ∀ i, e i = Pn * bv i := by
    intro i
    have h1 := hnum i
    rw [hdb i] at h1
    have hK0 : (K : ℤ) ≠ 0 := by exact_mod_cast hKpos.ne'
    apply mul_left_cancel₀ hK0
    linarith
  have hPpos : 0 < Pn := Rat.num_pos.mpr hq0
  have hPK : Pn < K := Rat.num_lt_denom_iff.mpr hq1
  set p : ℕ := Pn.toNat with hp
  have hpP : (p : ℤ) = Pn := Int.toNat_of_nonneg hPpos.le
  have hpK : p < K := by omega
  have hppos : 0 < p := by omega
  have hpKr : (p : ℝ) / K = 1 - a := by
    rw [← hq, Rat.cast_def, ← hPn, ← hK, ← hpP]; push_cast; ring
  haveI : NeZero K := ⟨hKpos.ne'⟩
  apply ereal_le_of_forall_pos
  intro ε hε
  have hltA : valueFn A f r M zA < ((tA + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hAt (EReal.coe_lt_coe_iff.mpr (by linarith))
  have hltB : valueFn A f r M zB < ((tB + ε : ℝ) : EReal) :=
    lt_of_le_of_lt hBt (EReal.coe_lt_coe_iff.mpr (by linarith))
  unfold valueFn at hltA hltB
  obtain ⟨vA, ⟨xA, hxA, hvA⟩, hltA'⟩ := sInf_lt_iff.mp hltA
  obtain ⟨vB, ⟨xB, hxB, hvB⟩, hltB'⟩ := sInf_lt_iff.mp hltB
  subst hvA hvB
  have hFA : f.eval (castVec xA) ≠ ⊤ := ne_top_of_lt hltA'
  have hFB : f.eval (castVec xB) ≠ ⊤ := ne_top_of_lt hltB'
  set α : Fin n → ℝ := fun j => (f.coord j (castVec xA j)).toReal with hα
  set β : Fin n → ℝ := fun j => (f.coord j (castVec xB j)).toReal with hβ
  have hαs : ∑ j, α j < tA + ε := by
    have := hltA'; rw [eval_eq_real f _ hFA] at this; exact EReal.coe_lt_coe_iff.mp this
  have hβs : ∑ j, β j < tB + ε := by
    have := hltB'; rw [eval_eq_real f _ hFB] at this; exact EReal.coe_lt_coe_iff.mp this
  have hαj : ∀ j, f.coord j (xA j) ≤ (α j : EReal) := fun j => le_of_eq (coord_eq_real f _ hFA j)
  have hβj : ∀ j, f.coord j (xB j) ≤ (β j : EReal) := fun j => le_of_eq (coord_eq_real f _ hFB j)
  set y : Fin n → ℤ := xB - xA with hy
  have hmvA : ∀ i, ∑ j, A i j * xA j = r i + (M : ℤ) * zA i := by
    intro i; have := congrFun hxA i; simpa [nsmul_eq_mul] using this
  have hmvB : ∀ i, ∑ j, A i j * xB j = r i + (M : ℤ) * zB i := by
    intro i; have := congrFun hxB i; simpa [nsmul_eq_mul] using this
  have hyA : mv A y = ((K * M : ℕ) : ℤ) • bv := by
    funext i
    simp only [mv, hy, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hmvA, hmvB, Pi.smul_apply,
      smul_eq_mul]
    have := hdb i
    simp only [hd] at this
    push_cast
    linear_combination (M : ℤ) * this
  obtain ⟨w, hw0, hwsum, hwA⟩ := obs5 hIDP hcls hMpos hA K hKpos bv y hyA
  let emb : Fin K → Fin p → Fin K := fun t s => t + Fin.castLE hpK.le s
  have hemb : ∀ t, Function.Injective (emb t) := by
    intro t s1 s2 h12
    have : Fin.castLE hpK.le s1 = Fin.castLE hpK.le s2 := add_left_cancel h12
    exact Fin.castLE_injective _ this
  set S : Fin K → Fin n → ℤ := fun t j => ∑ s, w (emb t s) j with hS
  have hS0 : ∀ t j, 0 ≤ S t j := fun t j => Finset.sum_nonneg (fun s _ => hw0 _ _)
  have hSle : ∀ t j, S t j ≤ |y j| := by
    intro t j; rw [← hwsum j]; exact sum_sub_le (emb t) (hemb t) (fun i => w i j) (fun i => hw0 i j)
  have hSsum : ∀ j, ∑ t, S t j = (p : ℤ) * |y j| := by
    intro j
    simp only [hS]
    rw [Finset.sum_comm]
    have : ∀ s : Fin p, ∑ t : Fin K, w (emb t s) j = |y j| := by
      intro s
      rw [← hwsum j]
      exact Fintype.sum_equiv (Equiv.addRight (Fin.castLE hpK.le s)) _ _ (fun t => rfl)
    rw [Finset.sum_congr rfl (fun s _ => this s)]
    simp
  set xt : Fin K → Fin n → ℤ := fun t j => xA j + sgn y j * S t j with hxt
  have hz0e : ∀ i, z0 i = zA i + Pn * bv i := by
    intro i; have := heb i; simp only [he] at this; linarith
  have hmvt : ∀ t, (fun i => ∑ j, A i j * xt t j) = r + M • z0 := by
    intro t; funext i
    show ∑ j, A i j * xt t j = r i + M • z0 i
    simp only [hxt, hS, mul_add, Finset.sum_add_distrib, hmvA, Pi.add_apply, Pi.smul_apply,
      nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ j, ∑ s, A i j * (sgn y j * w (emb t s) j) = ∑ s : Fin p, (M : ℤ) * bv i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have := congrFun (hwA (emb t s)) i
      simpa [mv] using this
    rw [h2, hz0e i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hpP]; ring
  let θ : Fin K → Fin n → ℝ := fun t j =>
    if y j = 0 then (p : ℝ) / K else (S t j : ℝ) / (|y j| : ℤ)
  have hθ : ∀ t j, 0 ≤ θ t j ∧ θ t j ≤ 1 := by
    intro t j
    simp only [θ]
    split_ifs with hyj
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by exact_mod_cast hKpos)]; exact_mod_cast hpK.le
    · have hpos : (0 : ℝ) < ((|y j| : ℤ) : ℝ) := by exact_mod_cast abs_pos.mpr hyj
      refine ⟨div_nonneg (by exact_mod_cast hS0 t j) hpos.le, ?_⟩
      rw [div_le_one hpos]; exact_mod_cast hSle t j
  have hpt : ∀ t j, (xt t j : ℝ) = xA j + θ t j * (xB j - xA j) := by
    intro t j
    simp only [hxt, θ]
    split_ifs with hyj
    · have hS00 : S t j = 0 := le_antisymm (by have := hSle t j; rwa [hyj, abs_zero] at this)
        (hS0 t j)
      have hxx : xB j = xA j := by
        have : y j = xB j - xA j := rfl
        omega
      rw [hS00, hxx]; simp
    · have hpos : ((|y j| : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hyj).ne'
      have hsy : ((sgn y j : ℤ) : ℝ) * ((|y j| : ℤ) : ℝ) = ((xB j : ℤ) : ℝ) - xA j := by
        have : sgn y j * |y j| = y j := by
          simp only [sgn]; split_ifs with h
          · simp [abs_of_nonneg h]
          · simp [abs_of_neg (not_le.mp h)]
        have h2 : y j = xB j - xA j := rfl
        rw [h2] at this
        exact_mod_cast this
      have hpos' : |((y j : ℤ) : ℝ)| ≠ 0 := by rw [← Int.cast_abs]; exact hpos
      push_cast at hsy ⊢
      rw [← hsy]
      field_simp
  set G : Fin K → ℝ := fun t => ∑ j, ((1 - θ t j) * α j + θ t j * β j) with hG
  have hval : ∀ t, valueFn A f r M z0 ≤ (G t : EReal) := by
    intro t
    refine le_trans (sInf_le ⟨xt t, hmvt t, rfl⟩) ?_
    apply eval_le
    intro j
    have hcv := coord_convex f j (xA j) (xB j) (α j) (β j) (θ t j) (hαj j) (hβj j)
      (hθ t j).1 (hθ t j).2
    have : castVec (xt t) j = (xA j : ℝ) + θ t j * ((xB j : ℝ) - xA j) := hpt t j
    rw [this]; exact hcv
  have hθsum : ∀ j, ∑ t, θ t j = p := by
    intro j
    by_cases hyj : y j = 0
    · simp only [θ, hyj, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    · simp only [θ, hyj, if_false]
      rw [← Finset.sum_div]
      have hpos : ((|y j| : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hyj).ne'
      rw [div_eq_iff hpos]
      have := hSsum j
      exact_mod_cast this
  have hGsum : ∑ t, G t = K * ∑ j, α j + p * (∑ j, β j - ∑ j, α j) := by
    simp only [hG]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ t, ((1 - θ t j) * α j + θ t j * β j) = K * α j + p * (β j - α j) := by
      intro j
      have e1 : ∀ t, (1 - θ t j) * α j + θ t j * β j = α j + θ t j * (β j - α j) := fun t => by ring
      simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, hθsum j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
  obtain ⟨t0, _, ht0⟩ := Finset.exists_min_image Finset.univ G Finset.univ_nonempty
  have hKG : (K : ℝ) * G t0 ≤ ∑ t, G t := by
    have : ∑ t : Fin K, G t0 ≤ ∑ t, G t := Finset.sum_le_sum (fun t _ => ht0 t (Finset.mem_univ _))
    simpa using this
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hGb : G t0 ≤ a * (∑ j, α j) + (1 - a) * ∑ j, β j := by
    rw [hGsum] at hKG
    have h2 : G t0 ≤ (K * ∑ j, α j + p * (∑ j, β j - ∑ j, α j)) / K := by
      rw [le_div_iff₀ hKr]; linarith
    have h1 : G t0 ≤ ∑ j, α j + ((p : ℝ) / K) * (∑ j, β j - ∑ j, α j) := by
      calc G t0 ≤ _ := h2
        _ = _ := by field_simp
    rw [hpKr] at h1; linarith
  refine le_trans (hval t0) (EReal.coe_le_coe_iff.mpr ?_)
  nlinarith
end Two
section Back
variable {m n : ℕ}
noncomputable def indic (x : Fin n → ℤ) : SepConvexExt n where
  coord j t := if 0 ≤ t ∧ t ≤ (x j : ℝ) then 0 else ⊤
  no_bot j t := by split_ifs <;> simp
  convex_epi j := by
    have : {q : ℝ × ℝ | (if 0 ≤ q.1 ∧ q.1 ≤ (x j : ℝ) then (0 : EReal) else ⊤) ≤ (q.2 : EReal)} =
        {q | 0 ≤ q.1 ∧ q.1 ≤ (x j : ℝ) ∧ 0 ≤ q.2} := by
      ext q; simp only [Set.mem_setOf_eq]; split_ifs with h
      · simp [h, EReal.coe_nonneg]
      · simp only [top_le_iff, EReal.coe_ne_top, false_iff]; tauto
    rw [this]
    intro q1 h1 q2 h2 a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at *
    obtain ⟨h11, h12, h13⟩ := h1
    obtain ⟨h21, h22, h23⟩ := h2
    refine ⟨by positivity, ?_, by positivity⟩
    nlinarith
lemma indic_eval_ne_top (x y : Fin n → ℤ) (h : (indic x).eval (castVec y) ≠ ⊤) :
    ∀ j, 0 ≤ y j ∧ y j ≤ x j := by
  intro j
  have := coord_ne_top (indic x) (castVec y) h j
  simp only [indic, castVec] at this
  split_ifs at this with hc
  · exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  · exact absurd rfl this
lemma indic_eval_zero (x y : Fin n → ℤ) (h : ∀ j, 0 ≤ y j ∧ y j ≤ x j) :
    (indic x).eval (castVec y) = 0 := by
  unfold SepConvexExt.eval
  apply Finset.sum_eq_zero
  intro j _
  simp only [indic, castVec]
  rw [if_pos ⟨by exact_mod_cast (h j).1, by exact_mod_cast (h j).2⟩]
lemma peel {M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (H : ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
      Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L})
    (b : Fin m → ℤ) (k : ℕ) (hk : 1 ≤ k) (x : Fin n → ℤ) (hx0 : ∀ j, 0 ≤ x j)
    (hx : mv A x = ((k * M : ℕ) : ℤ) • b) :
    ∃ x' : Fin n → ℤ, (∀ j, 0 ≤ x' j ∧ x' j ≤ x j) ∧ mv A x' = (M : ℤ) • b := by
  classical
  by_cases hb : b = 0
  · refine ⟨0, fun j => ⟨le_refl _, hx0 j⟩, ?_⟩
    subst hb; funext i; simp [mv]
  set L : AffineSubspace ℝ (Fin m → ℝ) := AffineSubspace.mk' 0 (Submodule.span ℝ {castVec b})
    with hLdef
  have hbne : castVec b ≠ 0 := by
    intro h; apply hb; apply castVec_injective; rw [h]; funext i; simp [castVec]
  have hL : Module.finrank ℝ L.direction = 1 := by
    rw [hLdef, AffineSubspace.direction_mk']; exact finrank_span_singleton hbne
  obtain ⟨F, hFc, hF⟩ := H (indic x) 0 L hL
  have hcv : ∀ c : ℤ, castVec (c • b) = (c : ℝ) • castVec b := by
    intro c; funext i; simp [castVec]
  have memL : ∀ c : ℤ, castVec (c • b) ∈ L := by
    intro c
    rw [hLdef, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, hcv]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have h0 : valueFn A (indic x) 0 M 0 ≤ 0 := by
    refine sInf_le ⟨0, ?_, ?_⟩
    · funext i; simp
    · rw [indic_eval_zero x 0 (fun j => ⟨le_refl _, hx0 j⟩)]
  have hkb : valueFn A (indic x) 0 M ((k : ℤ) • b) ≤ 0 := by
    refine sInf_le ⟨x, ?_, ?_⟩
    · funext i
      have := congrFun hx i
      simp only [mv, Pi.smul_apply, smul_eq_mul] at this
      show ∑ j, A i j * x j = (0 : Fin m → ℤ) i + M • (((k : ℤ) • b) i)
      rw [this, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    · rw [indic_eval_zero x x (fun j => ⟨hx0 j, le_refl _⟩)]
  have e0 : F (castVec (0 : Fin m → ℤ)) ≤ ((0 : ℝ) : EReal) := by
    rw [hF 0 (by simpa using memL 0)]; simpa using h0
  have ek : F (castVec ((k : ℤ) • b)) ≤ ((0 : ℝ) : EReal) := by
    rw [hF _ (memL k)]; simpa using hkb
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have := hFc (show (castVec (0 : Fin m → ℤ), (0 : ℝ)) ∈ {q | F q.1 ≤ (q.2 : EReal)} from e0)
    (show (castVec ((k : ℤ) • b), (0 : ℝ)) ∈ {q | F q.1 ≤ (q.2 : EReal)} from ek)
    (a := 1 - 1 / (k : ℝ)) (b := 1 / (k : ℝ))
    (by rw [sub_nonneg, div_le_one hkr]; exact_mod_cast hk) (by positivity) (by ring)
  have hpt : ((1 - 1 / (k : ℝ)) • (castVec (0 : Fin m → ℤ), (0 : ℝ)) +
      (1 / (k : ℝ)) • (castVec ((k : ℤ) • b), (0 : ℝ)) : (Fin m → ℝ) × ℝ) =
      (castVec ((1 : ℤ) • b), 0) := by
    rw [hcv, hcv]
    ext i
    · simp [castVec]; field_simp
    · simp
  rw [hpt] at this
  simp only [Set.mem_setOf_eq] at this
  rw [hF _ (memL 1), one_smul] at this
  have hlt : valueFn A (indic x) 0 M b < 1 := lt_of_le_of_lt this (by simp)
  unfold valueFn at hlt
  obtain ⟨v, ⟨x', hx', hv⟩, hvlt⟩ := sInf_lt_iff.mp hlt
  subst hv
  refine ⟨x', indic_eval_ne_top x x' (ne_top_of_lt (lt_of_lt_of_le hvlt le_top)) , ?_⟩
  · funext i
    have := congrFun hx' i
    change ∑ j, A i j * x' j = (0 : Fin m → ℤ) i + M • b i at this
    show ∑ j, A i j * x' j = (M : ℤ) * b i
    rw [this, Pi.zero_apply, zero_add, nsmul_eq_mul]
lemma decomp {M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (H : ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
      Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L})
    (b : Fin m → ℤ) : ∀ k : ℕ, ∀ x : Fin n → ℤ, (∀ j, 0 ≤ x j) →
      mv A x = (((k + 1) * M : ℕ) : ℤ) • b →
      ∃ xs : Fin (k + 1) → Fin n → ℤ, (∀ i, (∀ j, 0 ≤ xs i j) ∧ mv A (xs i) = (M : ℤ) • b) ∧
        x = ∑ i, xs i := by
  intro k
  induction k with
  | zero =>
    intro x hx0 hx
    refine ⟨fun _ => x, fun _ => ⟨hx0, by simpa using hx⟩, by simp⟩
  | succ k ih =>
    intro x hx0 hx
    obtain ⟨x', hx'b, hx'⟩ := peel H b (k + 2) (by omega) x hx0 hx
    have hr0 : ∀ j, 0 ≤ (x - x') j := fun j => by simp [(hx'b j).2]
    have hr : mv A (x - x') = (((k + 1) * M : ℕ) : ℤ) • b := by
      have e : mv A (x - x') = mv A x - mv A x' := by
        funext i; simp [mv, mul_sub, Finset.sum_sub_distrib]
      rw [e, hx, hx']
      funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    obtain ⟨xs, hxs, hsum⟩ := ih (x - x') hr0 hr
    refine ⟨Fin.cons x' xs, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact ⟨fun j => (hx'b j).1, hx'⟩
      · simp only [Fin.cons_succ]; exact hxs i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hsum]; abel
theorem idp_of_ext (cls : MatrixClass) (M : ℕ)
    (H : ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ cls →
      ∀ (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ L.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L}) :
    IDPAfterDilation cls M := by
  intro m n A hA b k x hx
  change castVec x ∈ (k : ℝ) • ((M : ℝ) • Pb A b) at hx
  change ∃ xs : Fin k → Fin n → ℤ, (∀ j, castVec (xs j) ∈ (M : ℝ) • Pb A b) ∧ x = ∑ j, xs j
  by_cases hne : (Pb A b).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hx; simp at hx
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    simp only [Nat.cast_zero, Set.zero_smul_set hne, smul_zero] at hx
    have hx0 : x = 0 := by
      apply castVec_injective
      rw [Set.mem_zero] at hx; rw [hx]; funext i; simp [castVec]
    refine ⟨fun _ => 0, fun _ => ?_, by simp [hx0]⟩
    simp only [Nat.cast_zero, Set.zero_smul_set hne, Set.mem_zero]
    funext i; simp [castVec]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    refine ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩
    have hQ : ((M : ℝ) • Pb A b).Nonempty := hne.smul_set
    simp only [Nat.cast_zero, Set.zero_smul_set hQ, Set.mem_zero] at hx
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    apply castVec_injective; rw [hx]; funext i; simp [castVec]
  rw [smul_smul, show ((k : ℝ) * (M : ℝ)) = ((k * M : ℕ) : ℝ) by push_cast; ring,
    mem_smul_Pb_int A b (Nat.mul_pos hkpos hMpos)] at hx
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨xs, hxs, hsum⟩ := decomp (H m n A hA) b k' x hx.1 hx.2
  refine ⟨xs, fun i => (mem_smul_Pb_int A b hMpos (xs i)).mpr (hxs i), hsum⟩
end Back
end FourBlockIP.FPT.L4
open FourBlockIP.FPT FourBlockIP.FPT.L4 in
theorem L4_solution_unused (cls : MatrixClass) (M : ℕ) (hcls : ClosedUnderInvertingColumns cls) :
    IDPAfterDilation cls M ↔
      ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m,n,A⟩ : SizedMatrix) ∈ cls →
        ∀ (f : SepConvexExt n) (r : Fin m → ℤ)
          (L : AffineSubspace ℝ (Fin m → ℝ)), Module.finrank ℝ L.direction = 1 →
          ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L} := by
  constructor
  · intro hIDP m n A hA f r L hL
    exact ext_of_multi _ _ (multi_of_two _ L hL (twoPoint_of_IDP hIDP hcls hA f r))
  · intro H
    exact idp_of_ext cls M H
section
namespace IDPDilation.OLAux
open FourBlockIP.FPT FourBlockIP.FPT.L4
theorem observation_5 (cls : MatrixClass) (M : ℕ) (hM : 0 < M) (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (x : Fin n → ℤ) (k : ℕ) (hk : 0 < k) (b : Fin m → ℤ)
    (hx : (fun i => ∑ j, A i j * x j) = ((k * M : ℕ) : ℤ) • b) :
    ∃ xs : Fin k → Fin n → ℤ, (∀ i j, 0 ≤ xs i j * x j ∧ |xs i j| ≤ |x j|) ∧
      (∀ i, (fun a => ∑ j, A a j * xs i j) = (M : ℤ) • b) ∧ ∑ i, xs i = x := by
  obtain ⟨w, hw0, hwsum, hwA⟩ := obs5 hIDP hcls hM hA k hk b x hx
  refine ⟨fun i j => sgn x j * w i j, ?_, ?_, ?_⟩
  · intro i j
    have h1 := hw0 i j
    have h2 : w i j ≤ |x j| := by
      rw [← hwsum j]
      exact Finset.single_le_sum (f := fun i => w i j) (fun i _ => hw0 i j) (Finset.mem_univ i)
    simp only [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h] at h2
      refine ⟨by nlinarith, ?_⟩
      rw [one_mul, abs_of_nonneg h1, abs_of_nonneg h]; exact h2
    · push Not at h
      rw [abs_of_neg h] at h2
      refine ⟨by nlinarith, ?_⟩
      rw [abs_of_neg h, neg_one_mul, abs_neg, abs_of_nonneg h1]; exact h2
  · intro i; exact hwA i
  · funext j
    rw [Finset.sum_apply]
    rw [← Finset.mul_sum, hwsum j]
    simp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
theorem pairwise_average (cls : MatrixClass) (M : ℕ) (hM : 0 < M) (hIDP : IDPAfterDilation cls M)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r z : Fin m → ℤ) (xA xB : Fin n → ℤ)
    (hxA : (fun i => ∑ j, A i j * xA j) = r + (M : ℤ) • (-z))
    (hxB : (fun i => ∑ j, A i j * xB j) = r + (M : ℤ) • z) :
    ∃ yA yB : Fin n → ℤ, (fun i => ∑ j, A i j * yA j) = r ∧ (fun i => ∑ j, A i j * yB j) = r ∧
      yA + yB = xA + xB ∧
      ∀ j, (min (xA j) (xB j) ≤ yA j ∧ yA j ≤ max (xA j) (xB j)) ∧
        (min (xA j) (xB j) ≤ yB j ∧ yB j ≤ max (xA j) (xB j)) := by
  have hy : (fun i => ∑ j, A i j * (xB - xA) j) = ((2 * M : ℕ) : ℤ) • z := by
    funext i
    have h1 := congrFun hxA i
    have h2 := congrFun hxB i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.sub_apply] at h1 h2 ⊢
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]
    push_cast; ring
  obtain ⟨ys, hconf, hAys, hsum⟩ :=
    observation_5 cls M hM hIDP hcls A hA (xB - xA) 2 (by norm_num) z hy
  refine ⟨xA + ys 0, xB - ys 0, ?_, ?_, ?_, ?_⟩
  · funext i
    have h1 := congrFun hxA i
    have h3 := congrFun (hAys 0) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h3 ⊢
    simp only [mul_add, Finset.sum_add_distrib, h1, h3]; ring
  · have h01 : ys 0 + ys 1 = xB - xA := by rw [← hsum, Fin.sum_univ_two]
    funext i
    have h2 := congrFun hxB i
    have h3 := congrFun (hAys 1) i
    have e : xB - ys 0 = xA + ys 1 := by rw [← sub_eq_iff_eq_add'.mpr h01.symm]; abel
    rw [e]
    have h1 := congrFun hxA i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at h1 h3 ⊢
    simp only [mul_add, Finset.sum_add_distrib, h1, h3]; ring
  · abel
  · intro j
    have := hconf 0 j
    simp only [Pi.sub_apply] at this
    obtain ⟨c1, c2⟩ := this
    simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total (xA j) (xB j) with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [abs_of_nonneg (by linarith : (0:ℤ) ≤ xB j - xA j)] at c2
      have : 0 ≤ ys 0 j := by
        rcases lt_or_eq_of_le h with h' | h'
        · nlinarith
        · have hb := abs_le.mp c2; linarith [hb.1]
      have hab := le_abs_self (ys 0 j)
      constructor <;> constructor <;> linarith
    · rw [min_eq_right h, max_eq_left h]
      rw [abs_of_nonpos (by linarith : xB j - xA j ≤ 0)] at c2
      have : ys 0 j ≤ 0 := by
        rcases lt_or_eq_of_le h with h' | h'
        · nlinarith
        · have hb := abs_le.mp c2; linarith [hb.2]
      have hab := neg_abs_le (ys 0 j)
      constructor <;> constructor <;> linarith
end IDPDilation.OLAux
end
section
open scoped Pointwise
namespace IDPDilation.DAAux
open FourBlockIP.FPT
theorem sum_mem_smul_of_convex {n : ℕ} {Q : Set (Fin n → ℝ)} (hQ : Convex ℝ Q) (c : ℕ) (hc : 0 < c)
    (q : Fin c → Fin n → ℝ) (hq : ∀ t, q t ∈ Q) : ∑ t, q t ∈ (c : ℝ) • Q := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hcR.ne']
  have : (c : ℝ)⁻¹ • ∑ t, q t = ∑ t, (c : ℝ)⁻¹ • q t := Finset.smul_sum
  rw [this]
  apply hQ.sum_mem
  · intro t _; positivity
  · simp [Finset.card_univ, Fintype.card_fin]; field_simp
  · intro t _; exact hq t
theorem idp_mul (cls : MatrixClass) (N c : ℕ) (hc : 0 < c) (h : IDPAfterDilation cls N) :
    IDPAfterDilation cls (c * N) := by
  intro m n A hA b
  have hP := h m n A hA b
  set P : Set (Fin n → ℝ) := {x : Fin n → ℝ | (∀ j, 0 ≤ x j) ∧
        (fun i => ∑ j, (A i j : ℝ) * x j) = castVec b} with hPdef
  have hPc : Convex ℝ P := by
    intro x hx y hy a b' ha hb hab
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1 j; have := hy.1 j; positivity
    · funext i
      have e1 := congrFun hx.2 i; have e2 := congrFun hy.2 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
      have : ∑ j, (A i j : ℝ) * (a * x j + b' * y j) =
          a * ∑ j, (A i j : ℝ) * x j + b' * ∑ j, (A i j : ℝ) * y j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [this, e1, e2, ← add_mul, hab, one_mul]
  have hQc : Convex ℝ ((N : ℝ) • P) := hPc.smul _
  intro k x hx
  have hx' : castVec x ∈ ((k * c : ℕ) : ℝ) • ((N : ℝ) • P) := by
    rw [smul_smul]; push_cast at hx ⊢; rw [smul_smul] at hx; rwa [mul_assoc]
  obtain ⟨xs, hxs, hsum⟩ := hP (k * c) x hx'
  refine ⟨fun l => ∑ t : Fin c, xs (finProdFinEquiv (l, t)), ?_, ?_⟩
  · intro l
    have := sum_mem_smul_of_convex hQc c hc (fun t => castVec (xs (finProdFinEquiv (l, t))))
      (fun t => hxs _)
    have hcv : castVec (∑ t : Fin c, xs (finProdFinEquiv (l, t))) =
        ∑ t, castVec (xs (finProdFinEquiv (l, t))) := by
      funext j; simp [castVec, Finset.sum_apply]
    rw [hcv]
    push_cast
    rw [smul_smul] at this
    exact this
  · rw [hsum, ← Finset.sum_product', ← (finProdFinEquiv).sum_comp]
    simp [Finset.univ_product_univ]
theorem dyadic_averaging (cls : MatrixClass) (N : ℕ) (hN : 0 < N) (hIDP : IDPAfterDilation cls N)
    (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls) (r : Fin m → ℤ) (ℓ : ℕ)
    (x : (Fin ℓ → Bool) → Fin n → ℤ) (z : (Fin ℓ → Bool) → Fin m → ℤ) (hz : ∑ s, z s = 0)
    (hx : ∀ s, (fun i => ∑ j, A i j * x s j) = r + ((2 ^ ℓ * N : ℕ) : ℤ) • z s) :
    ∃ y : (Fin ℓ → Bool) → Fin n → ℤ, (∀ s, (fun i => ∑ j, A i j * y s j) = r) ∧
      ∑ s, y s = ∑ s, x s ∧
      ∀ j (lo hi : ℤ), (∀ s, lo ≤ x s j ∧ x s j ≤ hi) → ∀ s, lo ≤ y s j ∧ y s j ≤ hi := by
  classical
  induction ℓ generalizing r with
  | zero =>
    refine ⟨x, fun s => ?_, rfl, fun j lo hi h s => h s⟩
    have hs : ∀ s' : Fin 0 → Bool, s' = s := fun s' => funext (fun i => i.elim0)
    have : z s = 0 := by
      rw [← hz, Fintype.sum_eq_single s (fun s' h' => absurd (hs s') h')]
    rw [hx s, this]; simp
  | succ ℓ ih =>
    set M' : ℕ := 2 ^ ℓ * N with hM'
    have hM'pos : 0 < M' := Nat.mul_pos (by positivity) hN
    have hIDP' : IDPAfterDilation cls M' := idp_mul cls N (2 ^ ℓ) (by positivity) hIDP
    let s0 : (Fin ℓ → Bool) → (Fin (ℓ + 1) → Bool) := fun t => Fin.cons false t
    let s1 : (Fin ℓ → Bool) → (Fin (ℓ + 1) → Bool) := fun t => Fin.cons true t
    have hsplit : ∀ (F : (Fin (ℓ + 1) → Bool) → Fin n → ℤ), ∑ s, F s = ∑ t, (F (s0 t) + F (s1 t)) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.consEquiv]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => add_comm _ _)
    have hsplitz : ∀ (F : (Fin (ℓ + 1) → Bool) → Fin m → ℤ), ∑ s, F s = ∑ t, (F (s0 t) + F (s1 t)) := by
      intro F
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.consEquiv]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => add_comm _ _)
    set w : (Fin ℓ → Bool) → Fin m → ℤ := fun t => z (s0 t) + z (s1 t) with hw
    have hwsum : ∑ t, w t = 0 := by rw [← hsplitz z]; exact hz
    have hpair : ∀ t, ∃ y0 y1 : Fin n → ℤ,
        (fun i => ∑ j, A i j * y0 j) = r + ((M' : ℕ) : ℤ) • w t ∧
        (fun i => ∑ j, A i j * y1 j) = r + ((M' : ℕ) : ℤ) • w t ∧
        y0 + y1 = x (s0 t) + x (s1 t) ∧
        ∀ j, (min (x (s0 t) j) (x (s1 t) j) ≤ y0 j ∧ y0 j ≤ max (x (s0 t) j) (x (s1 t) j)) ∧
          (min (x (s0 t) j) (x (s1 t) j) ≤ y1 j ∧ y1 j ≤ max (x (s0 t) j) (x (s1 t) j)) := by
      intro t
      have e2 : ((2 ^ (ℓ + 1) * N : ℕ) : ℤ) = 2 * (M' : ℤ) := by rw [hM']; push_cast; ring
      apply IDPDilation.OLAux.pairwise_average cls M' hM'pos hIDP' hcls A hA
        (r + ((M' : ℕ) : ℤ) • w t) (z (s1 t) - z (s0 t))
      · rw [hx (s0 t), e2]; funext i; simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply, Pi.sub_apply]; ring
      · rw [hx (s1 t), e2]; funext i; simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.sub_apply]; ring
    choose y0 y1 hy0 hy1 hysum hybd using hpair
    obtain ⟨g0, hg0, hg0s, hg0b⟩ := ih r y0 w hwsum hy0
    obtain ⟨g1, hg1, hg1s, hg1b⟩ := ih r y1 w hwsum hy1
    let y : (Fin (ℓ + 1) → Bool) → Fin n → ℤ := fun s => if s 0 then g1 (Fin.tail s) else g0 (Fin.tail s)
    have hy_s0 : ∀ t, y (s0 t) = g0 t := by intro t; simp [y, s0]
    have hy_s1 : ∀ t, y (s1 t) = g1 t := by intro t; simp [y, s1]
    have hcover : ∀ s : Fin (ℓ + 1) → Bool, s = s0 (Fin.tail s) ∨ s = s1 (Fin.tail s) := by
      intro s
      cases h : s 0
      · left; simp only [s0]; rw [← h]; exact (Fin.cons_self_tail s).symm
      · right; simp only [s1]; rw [← h]; exact (Fin.cons_self_tail s).symm
    refine ⟨y, ?_, ?_, ?_⟩
    · intro s
      rcases hcover s with h | h <;> rw [h]
      · rw [hy_s0]; exact hg0 _
      · rw [hy_s1]; exact hg1 _
    · rw [hsplit y, hsplit x]
      simp only [hy_s0, hy_s1]
      rw [Finset.sum_add_distrib, hg0s, hg1s, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun t _ => hysum t)
    · intro j lo hi hb
      have h0 : ∀ t, lo ≤ y0 t j ∧ y0 t j ≤ hi := by
        intro t
        obtain ⟨⟨a1, a2⟩, _⟩ := hybd t j
        have b0 := hb (s0 t); have b1 := hb (s1 t)
        constructor
        · exact le_trans (le_min b0.1 b1.1) a1
        · exact le_trans a2 (max_le b0.2 b1.2)
      have h1 : ∀ t, lo ≤ y1 t j ∧ y1 t j ≤ hi := by
        intro t
        obtain ⟨_, ⟨a1, a2⟩⟩ := hybd t j
        have b0 := hb (s0 t); have b1 := hb (s1 t)
        constructor
        · exact le_trans (le_min b0.1 b1.1) a1
        · exact le_trans a2 (max_le b0.2 b1.2)
      intro s
      rcases hcover s with h | h <;> rw [h]
      · rw [hy_s0]; exact hg0b j lo hi h0 _
      · rw [hy_s1]; exact hg1b j lo hi h1 _
end IDPDilation.DAAux
end
section
namespace IDPDilation.UNAux
open FourBlockIP.FPT
theorem idp_union (cls₁ cls₂ : MatrixClass) (M M' : ℕ) (hM : 0 < M) (hM' : 0 < M')
    (h₁ : IDPAfterDilation cls₁ M) (h₂ : IDPAfterDilation cls₂ M') :
    IDPAfterDilation (cls₁ ∪ cls₂) (M * M') := by
  intro m n A hA b
  rcases hA with hA | hA
  · have := IDPDilation.DAAux.idp_mul cls₁ M M' hM' h₁
    rw [mul_comm]
    exact this m n A hA b
  · exact IDPDilation.DAAux.idp_mul cls₂ M' M hM h₂ m n A hA b
end IDPDilation.UNAux
end
open FourBlockIP.FPT in
theorem solution (cls₁ cls₂ : MatrixClass) (M M' : ℕ) (hM : 0 < M) (hM' : 0 < M')
    (h₁ : IDPAfterDilation cls₁ M) (h₂ : IDPAfterDilation cls₂ M') :
    IDPAfterDilation (cls₁ ∪ cls₂) (M * M') :=
  IDPDilation.UNAux.idp_union cls₁ cls₂ M M' hM hM' h₁ h₂
