-- Prove2me | solution 1 for DiestelGraphTheory.four_arc_pairing
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:30:10.826448+00:00
-- url     : https://prove2.me/submissions/5e9472b6-ecbf-476d-afbd-0ead2f26f1e3

import Theorems.hex_1f.hex_60.Thm_DiestelGraphTheory_four_arc_sectors
import Theorems.hex_d3.hex_ac.Thm_JordanCurve_jordan_curve_theorem

open Set Metric DiestelGraphTheory

set_option maxHeartbeats 4000000

/- The transport to the product plane follows the verified polygonal Jordan proof. -/
private theorem jordan_prod {P : Set (ℝ × ℝ)} (hP : Nonempty (P ≃ₜ unitCircle)) :
    ∃ I J : Set (ℝ × ℝ), IsOpen I ∧ IsOpen J ∧ IsConnected I ∧ IsConnected J ∧
      Disjoint I J ∧ I ∪ J = Pᶜ ∧ frontier I = P ∧ frontier J = P := by
  obtain ⟨h⟩ := hP
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomeomorph
  have he : ∀ v, e v = (v 0, v 1) := fun v => rfl
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      e v ∈ unitCircle := by
    intro v
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, he]
    simp only [unitCircle, mem_ofPred_eq, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_eq_one
  let γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun v => e.symm (h.symm ⟨e v, (hnorm v).1 v.2⟩ : P)
  have hγc : Continuous γ :=
    e.symm.continuous.comp (continuous_subtype_val.comp (h.symm.continuous.comp
      ((e.continuous.comp continuous_subtype_val).subtype_mk _)))
  have hγi : Function.Injective γ := by
    intro v w hvw
    have h1 := h.symm.injective (Subtype.ext (e.symm.injective hvw))
    exact Subtype.ext (e.injective (congrArg Subtype.val h1))
  have hrange : range γ = e ⁻¹' P := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      simp only [γ, mem_preimage, Homeomorph.apply_symm_apply]
      exact (h.symm _).2
    · intro hw
      set q := h ⟨e w, hw⟩
      have hq : e (e.symm q.1) ∈ unitCircle := by simp
      refine ⟨⟨e.symm q.1, (hnorm _).2 hq⟩, ?_⟩
      have : (⟨e (e.symm q.1), hq⟩ : unitCircle) = q := Subtype.ext (by simp)
      simp only [γ, this, q, Homeomorph.symm_apply_apply]
  obtain ⟨I, J, hIo, hJo, hIc, hJc, -, -, hd, hU, hfI, hfJ⟩ :=
    JordanCurve.jordan_curve_theorem γ hγc hγi
  have hPP : e.symm ⁻¹' (e ⁻¹' P) = P := by ext z; simp
  refine ⟨e.symm ⁻¹' I, e.symm ⁻¹' J, hIo.preimage e.symm.continuous,
    hJo.preimage e.symm.continuous, ?_, ?_, hd.preimage _, ?_, ?_, ?_⟩
  · rw [e.preimage_symm]; exact hIc.image _ e.continuous.continuousOn
  · rw [e.preimage_symm]; exact hJc.image _ e.continuous.continuousOn
  · rw [← preimage_union, hU, hrange, preimage_compl, hPP]
  · rw [← e.symm.preimage_frontier, hfI, hrange, hPP]
  · rw [← e.symm.preimage_frontier, hfJ, hrange, hPP]

private theorem join_arcs_as_circle {x y : ℝ × ℝ} (p q : Path x y)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hMeet : ∀ z ∈ range p, z ∈ range q → z = x ∨ z = y) :
    Nonempty ((range p ∪ range q : Set (ℝ × ℝ)) ≃ₜ unitCircle) := by
  classical
  have coordinates (a : unitCircle) : a.val.1 ^ 2 + a.val.2 ^ 2 = 1 := a.property
  have bounds (a : unitCircle) : -(1 : ℝ) ≤ a.val.1 ∧ a.val.1 ≤ 1 :=
    abs_le_of_sq_le_sq' (by nlinarith [coordinates a, sq_nonneg a.val.2]) zero_le_one
  let t (a : unitCircle) : unitInterval :=
    ⟨(a.val.1 + 1) / 2, ⟨by linarith [(bounds a).1], by linarith [(bounds a).2]⟩⟩
  have ht : Continuous t :=
    (((continuous_fst.comp continuous_subtype_val).add continuous_const).div_const 2).subtype_mk _
  have axis (a : unitCircle) (ha : a.val.2 = 0) : t a = 0 ∨ t a = 1 := by
    have hsq : a.val.1 ^ 2 = (1 : ℝ) ^ 2 := by nlinarith [coordinates a]
    have habs : |a.val.1| = 1 := by
      simpa using (sq_eq_sq_iff_abs_eq_abs a.val.1 (1 : ℝ)).mp hsq
    rcases le_total a.val.1 0 with h | h
    · rw [abs_of_nonpos h] at habs
      exact Or.inl (Subtype.ext (by change (a.val.1 + 1) / 2 = 0; linarith))
    · rw [abs_of_nonneg h] at habs
      exact Or.inr (Subtype.ext (by change (a.val.1 + 1) / 2 = 1; linarith))
  have agree (a : unitCircle) (ha : a.val.2 = 0) : p (t a) = q (t a) := by
    rcases axis a ha with h | h <;> simp [h]
  let f (a : unitCircle) : ℝ × ℝ := if a.val.2 ≤ 0 then p (t a) else q (t a)
  have hf : Continuous f :=
    Continuous.if_le (p.continuous.comp ht) (q.continuous.comp ht)
      (continuous_snd.comp continuous_subtype_val) continuous_const agree
  have absc (a b : unitCircle) (hab : t a = t b) :
      a.val.1 = b.val.1 ∧ |a.val.2| = |b.val.2| := by
    have h := congrArg (fun s : unitInterval => (s : ℝ)) hab
    change (a.val.1 + 1) / 2 = (b.val.1 + 1) / 2 at h
    have hx : a.val.1 = b.val.1 := by linarith
    refine ⟨hx, (sq_eq_sq_iff_abs_eq_abs _ _).mp ?_⟩
    have h' := coordinates a
    rw [hx] at h'
    linarith [h', coordinates b]
  have cross {a b : unitCircle} (ha : a.val.2 ≤ 0) (hb : 0 < b.val.2)
      (hab : p (t a) = q (t b)) : False := by
    rcases hMeet _ ⟨_, rfl⟩ ⟨_, hab.symm⟩ with hx | hy
    · have hh : t b = 0 := hq (hab.symm.trans (hx.trans q.source.symm))
      have h' := congrArg (fun s : unitInterval => (s : ℝ)) hh
      change (b.val.1 + 1) / 2 = 0 at h'
      have h1 : b.val.1 = -1 := by linarith
      have hc := coordinates b
      rw [h1] at hc
      norm_num at hc
      exact hb.ne' hc
    · have hh : t b = 1 := hq (hab.symm.trans (hy.trans q.target.symm))
      have h' := congrArg (fun s : unitInterval => (s : ℝ)) hh
      change (b.val.1 + 1) / 2 = 1 at h'
      have h1 : b.val.1 = 1 := by linarith
      have hc := coordinates b
      rw [h1] at hc
      norm_num at hc
      exact hb.ne' hc
  have hinj : Function.Injective f := by
    intro a b h
    change (if a.val.2 ≤ 0 then p (t a) else q (t a)) =
      (if b.val.2 ≤ 0 then p (t b) else q (t b)) at h
    by_cases ha : a.val.2 ≤ 0 <;> by_cases hb : b.val.2 ≤ 0
    · simp only [if_pos ha, if_pos hb] at h
      obtain ⟨hx, hy⟩ := absc a b (hp h)
      rw [abs_of_nonpos ha, abs_of_nonpos hb] at hy
      exact Subtype.ext (Prod.ext hx (neg_inj.mp hy))
    · simp only [if_pos ha, if_neg hb] at h
      exact (cross ha (lt_of_not_ge hb) h).elim
    · simp only [if_neg ha, if_pos hb] at h
      exact (cross hb (lt_of_not_ge ha) h.symm).elim
    · simp only [if_neg ha, if_neg hb] at h
      obtain ⟨hx, hy⟩ := absc a b (hq h)
      rw [abs_of_pos (lt_of_not_ge ha), abs_of_pos (lt_of_not_ge hb)] at hy
      exact Subtype.ext (Prod.ext hx hy)
  have hRange : range f = range p ∪ range q := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      by_cases h : a.val.2 ≤ 0
      · exact Or.inl ⟨t a, (if_pos h).symm⟩
      · exact Or.inr ⟨t a, (if_neg h).symm⟩
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · let s : ℝ := 2 * (u : ℝ) - 1
        have hs : -1 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith [u.property.1],
          by dsimp [s]; linarith [u.property.2]⟩
        have hs2 : 0 ≤ 1 - s ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2])
            (show 0 ≤ 1 + s by linarith [hs.1])]
        let a : unitCircle := ⟨(s, -Real.sqrt (1 - s ^ 2)), by
          change s ^ 2 + (-Real.sqrt (1 - s ^ 2)) ^ 2 = 1
          rw [neg_sq, Real.sq_sqrt hs2]
          ring⟩
        have hta : t a = u := Subtype.ext (by change (s + 1) / 2 = (u : ℝ); dsimp [s]; ring)
        refine ⟨a, ?_⟩
        have ha : a.val.2 ≤ 0 := neg_nonpos.mpr (Real.sqrt_nonneg _)
        simp only [f, if_pos ha, hta]
      · let s : ℝ := 2 * (u : ℝ) - 1
        have hs : -1 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith [u.property.1],
          by dsimp [s]; linarith [u.property.2]⟩
        have hs2 : 0 ≤ 1 - s ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ 1 - s by linarith [hs.2])
            (show 0 ≤ 1 + s by linarith [hs.1])]
        let a : unitCircle := ⟨(s, Real.sqrt (1 - s ^ 2)), by
          change s ^ 2 + (Real.sqrt (1 - s ^ 2)) ^ 2 = 1
          rw [Real.sq_sqrt hs2]
          ring⟩
        have hta : t a = u := Subtype.ext (by change (s + 1) / 2 = (u : ℝ); dsimp [s]; ring)
        have ha : 0 ≤ a.val.2 := Real.sqrt_nonneg _
        refine ⟨a, ?_⟩
        by_cases h : a.val.2 ≤ 0
        · simpa only [f, if_pos h, hta] using agree a (le_antisymm h ha)
        · simp only [f, if_neg h, hta]
  have hc : IsClosed unitCircle := by
    unfold unitCircle
    exact isClosed_eq (by fun_prop) continuous_const
  have hB : Bornology.IsBounded unitCircle := by
    apply (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset
    intro a ha
    have hb₁ : |a.1| ≤ 1 := abs_le_of_sq_le_sq (by
      have hh : a.1 ^ 2 + a.2 ^ 2 = 1 := ha
      nlinarith [sq_nonneg a.2]) zero_le_one
    have hb₂ : |a.2| ≤ 1 := abs_le_of_sq_le_sq (by
      have hh : a.1 ^ 2 + a.2 ^ 2 = 1 := ha
      nlinarith [sq_nonneg a.1]) zero_le_one
    simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] using
      (max_le_iff.mpr ⟨hb₁, hb₂⟩)
  letI : CompactSpace unitCircle := isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded hc hB)
  exact ⟨((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)).symm⟩

private theorem trans_injective {a b c : (ℝ × ℝ)} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ z ∈ range p, z ∈ range q → z = b) : Function.Injective (p.trans q) := by
  intro x y h
  rw [Path.trans_apply, Path.trans_apply] at h
  apply Subtype.ext
  split_ifs at h with hx hy
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hp h)
    change 2 * (x : ℝ) = 2 * (y : ℝ) at hh
    linarith
  · have hb := hmeet _ ⟨_, rfl⟩ ⟨_, h.symm⟩
    have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq (h.symm.trans (hb.trans q.source.symm)))
    change 2 * (y : ℝ) - 1 = 0 at hh
    linarith
  · have hb := hmeet _ ⟨_, rfl⟩ ⟨_, h⟩
    have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq (h.trans (hb.trans q.source.symm)))
    change 2 * (x : ℝ) - 1 = 0 at hh
    linarith
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq h)
    change 2 * (x : ℝ) - 1 = 2 * (y : ℝ) - 1 at hh
    linarith

private theorem preconnected_open_spoke {o x : ℝ × ℝ} (p : Path o x) (hp : Function.Injective p) :
    IsPreconnected (Set.range p \ {o}) := by
  have heq : Set.range p \ {o} = p '' Ioi (0 : unitInterval) := by
    ext z
    constructor
    · rintro ⟨⟨t, rfl⟩, hn⟩
      have htn : t ≠ 0 := by
        intro h
        exact hn (Set.mem_singleton_iff.mpr (h ▸ p.source))
      exact ⟨t, unitInterval.pos_iff_ne_zero.mpr htn, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, rfl⟩, ?_⟩
      intro h
      exact (lt_of_lt_of_le ht (le_refl t)).ne' (hp ((Set.mem_singleton_iff.mp h).trans p.source.symm))
  rw [heq]
  exact isPreconnected_Ioi.image _ p.continuous.continuousOn

theorem solution (o : ℝ × ℝ) (x : Fin 4 → ℝ × ℝ) (e : Fin 4 → Set (ℝ × ℝ))
    (hArc : ∀ i, IsArcBetween (e i) o (x i))
    (hMeet : ∀ i j, i ≠ j → e i ∩ e j ⊆ {o}) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ (p : Path (x (σ 0)) (x (σ 2))) (q : Path (x (σ 1)) (x (σ 3))),
        Function.Injective p → o ∉ Set.range p →
        (∀ z ∈ Set.range p, ∀ i, z ∈ e i →
          z = x i ∧ (i = σ 0 ∨ i = σ 2)) →
        (∀ z ∈ Set.range q, ∀ i, z ∈ e i →
          z = x i ∧ (i = σ 1 ∨ i = σ 3)) →
        ¬ Disjoint (Set.range p) (Set.range q) := by
  classical
  obtain ⟨σ, hLocal⟩ := four_arc_sectors o x e hArc hMeet
  refine ⟨σ, ?_⟩
  intro p q hp hpo hpE hqE hpq
  choose f hf he hf0 hf1 using fun i => (hArc i).2
  let α (i : Fin 4) : Path o (x i) :=
    { toFun := f i, continuous_toFun := (hf i).continuous, source' := hf0 i, target' := hf1 i }
  have hrange (i : Fin 4) : range (α i) = e i := he i
  have hα (i : Fin 4) : Function.Injective (α i) := (hf i).injective
  have hoE (i : Fin 4) : o ∈ e i := hrange i ▸ (α i).source_mem_range
  have hxE (i : Fin 4) : x i ∈ e i := hrange i ▸ (α i).target_mem_range
  have hxNe (i : Fin 4) : x i ≠ o := by
    intro hx
    have h01 : (1 : unitInterval) = 0 := hα i ((α i).target.trans (hx.trans (α i).source.symm))
    have h' := congrArg (fun t : unitInterval => (t : ℝ)) h01
    norm_num at h'
  let a := (α (σ 0)).symm.trans (α (σ 2))
  have ha : Function.Injective a := by
    apply trans_injective
    · exact (hα (σ 0)).comp unitInterval.symm_bijective.injective
    · exact hα (σ 2)
    · intro z h₀ h₂
      rw [Path.symm_range, hrange] at h₀
      rw [hrange] at h₂
      exact mem_singleton_iff.mp
        (hMeet _ _ (σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)) ⟨h₀, h₂⟩)
  have haRange : range a = e (σ 0) ∪ e (σ 2) := by
    rw [show a = _ from rfl, Path.trans_range, Path.symm_range, hrange, hrange]
  have haP (z : ℝ × ℝ) (hzp : z ∈ range p) (hza : z ∈ range a) :
      z = x (σ 0) ∨ z = x (σ 2) := by
    rw [haRange] at hza
    exact hza.elim (fun h => Or.inl (hpE z hzp _ h).1) (fun h => Or.inr (hpE z hzp _ h).1)
  let C := range p ∪ range a
  obtain ⟨I, J, hI, hJ, _, _, hIJ, hC, hFrontI, hFrontJ⟩ :=
    jordan_prod (join_arcs_as_circle p a hp ha haP)
  have hoC : o ∈ C := Or.inr (haRange.symm ▸ Or.inl (hoE (σ 0)))
  have hOpenP : IsOpen (range p)ᶜ := (isCompact_range p.continuous).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hbP⟩ := Metric.isOpen_iff.mp hOpenP o hpo
  obtain ⟨r, hr, hrδ, U, W, hU, hW, hUc, hWc, _, hCover, hHitU, hHitW⟩ := hLocal δ hδ
  have hSmallP : Metric.ball o r ⊆ (range p)ᶜ := (Metric.ball_subset_ball hrδ.le).trans hbP
  have hCoverC : U ∪ W = Metric.ball o r \ C := by
    rw [hCover]
    ext z
    change (z ∈ Metric.ball o r ∧ ¬ (z ∈ e (σ 0) ∨ z ∈ e (σ 2))) ↔
      (z ∈ Metric.ball o r ∧ ¬ (z ∈ range p ∨ z ∈ range a))
    rw [haRange]
    constructor
    · rintro ⟨hb, hn⟩
      exact ⟨hb, fun h => h.elim (hSmallP hb) hn⟩
    · rintro ⟨hb, hn⟩
      exact ⟨hb, fun h => hn (Or.inr h)⟩
  let E₁ := e (σ 1) \ {o}
  let E₃ := e (σ 3) \ {o}
  let D := (E₁ ∪ range q) ∪ E₃
  have hE₁ : IsPreconnected E₁ := by
    change IsPreconnected (e (σ 1) \ {o})
    rw [← hrange]
    exact preconnected_open_spoke _ (hα _)
  have hE₃ : IsPreconnected E₃ := by
    change IsPreconnected (e (σ 3) \ {o})
    rw [← hrange]
    exact preconnected_open_spoke _ (hα _)
  have hqConn : IsPreconnected (range q) := isPreconnected_range q.continuous
  have hD : IsPreconnected D := by
    have hLeft : x (σ 3) ∈ E₁ ∪ range q := Or.inr q.target_mem_range
    have hRight : x (σ 3) ∈ E₃ := ⟨hxE _, hxNe _⟩
    exact IsPreconnected.union (x (σ 3)) hLeft hRight (by
      exact IsPreconnected.union (x (σ 1)) (show x (σ 1) ∈ E₁ from ⟨hxE _, hxNe _⟩)
        q.source_mem_range hE₁ hqConn) hE₃
  have arm_off (i : Fin 4) (hi₀ : i ≠ σ 0) (hi₂ : i ≠ σ 2)
      {z : ℝ × ℝ} (hz : z ∈ e i \ {o}) : z ∉ C := by
    rintro (hpz | haz)
    · exact (hpE z hpz i hz.1).2.elim hi₀ hi₂
    · rw [haRange] at haz
      rcases haz with hh | hh
      · exact hz.2 (hMeet i _ hi₀ ⟨hz.1, hh⟩)
      · exact hz.2 (hMeet i _ hi₂ ⟨hz.1, hh⟩)
  have hDC : D ⊆ Cᶜ := by
    rintro z ((hz | hz) | hz)
    · exact arm_off _ (σ.injective.ne (by decide : (1 : Fin 4) ≠ 0))
        (σ.injective.ne (by decide : (1 : Fin 4) ≠ 2)) hz
    · rintro (hpz | haz)
      · exact Set.disjoint_left.mp hpq hpz hz
      · rw [haRange] at haz
        rcases haz with hh | hh
        · rcases (hqE z hz _ hh).2 with he | he
          · exact (σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)) he
          · exact (σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)) he
        · rcases (hqE z hz _ hh).2 with he | he
          · exact (σ.injective.ne (by decide : (2 : Fin 4) ≠ 1)) he
          · exact (σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)) he
    · exact arm_off _ (σ.injective.ne (by decide : (3 : Fin 4) ≠ 0))
        (σ.injective.ne (by decide : (3 : Fin 4) ≠ 2)) hz
  have hUC : U ⊆ Metric.ball o r \ C := hCoverC ▸ subset_union_left
  have hWC : W ⊆ Metric.ball o r \ C := hCoverC ▸ subset_union_right
  have side_impossible (L R : Set (ℝ × ℝ)) (hL : IsOpen L) (hR : IsOpen R)
      (hDisj : Disjoint L R) (hSides : L ∪ R = Cᶜ) (hFrontR : frontier R = C)
      (hDL : D ⊆ L) : False := by
    have local_in (S : Set (ℝ × ℝ)) (hc : IsPreconnected S)
        (hSmall : S ⊆ Metric.ball o r \ C) (hHit : (S ∩ D).Nonempty) : S ⊆ L := by
      apply hc.subset_left_of_subset_union hL hR hDisj
      · rw [hSides]
        exact fun _ hz => (hSmall hz).2
      · obtain ⟨z, hz, hdz⟩ := hHit
        exact ⟨z, hz, hDL hdz⟩
    have hUL : U ⊆ L := by
      obtain ⟨z, hz, hze⟩ := hHitU
      refine local_in U hUc hUC ⟨z, hz, Or.inl (Or.inl ⟨hze, ?_⟩)⟩
      intro h
      exact (hUC hz).2 (mem_singleton_iff.mp h ▸ hoC)
    have hWL : W ⊆ L := by
      obtain ⟨z, hz, hze⟩ := hHitW
      refine local_in W hWc hWC ⟨z, hz, Or.inr ⟨hze, ?_⟩⟩
      intro h
      exact (hWC hz).2 (mem_singleton_iff.mp h ▸ hoC)
    have hoCl : o ∈ closure R := frontier_subset_closure (hFrontR.symm ▸ hoC)
    obtain ⟨z, hzB, hzR⟩ := mem_closure_iff.mp hoCl _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hzC : z ∉ C := by
      have hz : z ∈ L ∪ R := Or.inr hzR
      rw [hSides] at hz
      exact hz
    have hz : z ∈ U ∪ W := hCoverC.symm ▸ ⟨hzB, hzC⟩
    exact Set.disjoint_left.mp hDisj (hz.elim (fun h => hUL h) (fun h => hWL h)) hzR
  have hDU : D ⊆ I ∪ J := hC.symm ▸ hDC
  rcases hD.subset_or_subset hI hJ hIJ hDU with h | h
  · exact side_impossible I J hI hJ hIJ hC hFrontJ h
  · exact side_impossible J I hJ hI hIJ.symm ((union_comm J I).trans hC) hFrontI h
