-- Prove2me | solution 1 for DeliberationMatching.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:17:18.13657+00:00
-- url     : https://prove2.me/submissions/c463a847-c04f-4b5e-8a5c-5e08a4c11aba

import Mathlib
import Definitions.hex_b7.hex_f3.Def_DeliberationMatching_QuantileView

set_option autoImplicit false

open DeliberationMatching

open MeasureTheory Set
open scoped Classical
noncomputable section

private def loc (rev : Bool) (r s : ℝ) := if rev then r - s else r + s
private def block (rev : Bool) (r a b : ℝ) := if rev then Icc (r-b) (r-a) else Icc (r+a) (r+b)
private def seg (rev : Bool) (r a b : ℝ) : Measure ℝ := volume.restrict (block rev r a b)
private def graph (rev : Bool) (r t a b s : ℝ) : ℝ × ℝ := (loc rev r s, loc rev t (a+b-s))
private def matchSeg (rev : Bool) (r t a b : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc a b)).map (graph rev r t a b)

private lemma loc_meas (rev : Bool) (r : ℝ) : Measurable (loc rev r) := by
  cases rev
  · exact measurable_const.add measurable_id
  · exact measurable_const.sub measurable_id

private lemma loc_map (rev : Bool) (r a b : ℝ) :
    (volume.restrict (Icc a b)).map (loc rev r) = seg rev r a b := by
  have hp : MeasurePreserving (loc rev r) volume volume := by
    cases rev
    · exact measurePreserving_add_left volume r
    · exact volume.measurePreserving_sub_left r
  have hs : MeasurableSet (block rev r a b) := by cases rev <;> exact measurableSet_Icc
  have he : (loc rev r) ⁻¹' (block rev r a b) = Icc a b := by
    ext x
    cases rev <;> simp [loc,block] <;> constructor <;> intro h <;> constructor <;> linarith
  unfold seg
  rw [← hp.map_eq, Measure.restrict_map hp.measurable hs, he, hp.map_eq]

private lemma graph_meas (rev : Bool) (r t a b : ℝ) : MeasurableEmbedding (graph rev r t a b) := by
  apply Measurable.measurableEmbedding
  · unfold graph loc; cases rev <;> simp <;> fun_prop
  · intro x y h
    have hh := congrArg Prod.fst h
    cases rev <;> simpa [graph,loc] using hh

private lemma marginals (rev : Bool) (r t a b : ℝ) :
    (matchSeg rev r t a b).map Prod.fst = seg rev r a b ∧
    (matchSeg rev r t a b).map Prod.snd = seg rev t a b := by
  have h := (graph_meas rev r t a b).measurable
  unfold matchSeg
  rw [Measure.map_map measurable_fst h, Measure.map_map measurable_snd h]
  refine ⟨loc_map rev r a b, ?_⟩
  change (volume.restrict (Icc a b)).map ((loc rev t) ∘ loc true (a+b)) = _
  rw [← Measure.map_map (loc_meas _ _) (loc_meas _ _), loc_map]
  simpa [seg,block] using loc_map rev t a b

private lemma seg_split (rev : Bool) (r a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    seg rev r a b + seg rev r b c = seg rev r a c := by
  rw [← loc_map, ← loc_map, ← loc_map, ← Measure.map_add _ _ (loc_meas rev r)]
  have hd : AEDisjoint (volume : Measure ℝ) (Icc a b) (Icc b c) := by
    apply measure_mono_null _ (measure_singleton b)
    intro x hx
    exact mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
  rw [← Measure.restrict_union₀ hd measurableSet_Icc.nullMeasurableSet,
    Icc_union_Icc_eq_Icc hab hbc]

private lemma seg_size (rev : Bool) (r a b : ℝ) :
    seg rev r a b univ = ENNReal.ofReal (b-a) := by
  rw [← loc_map, Measure.map_apply (loc_meas _ _) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ, Real.volume_Icc]

private lemma match_size (rev : Bool) (r t a b : ℝ) :
    matchSeg rev r t a b univ = ENNReal.ofReal (b-a) := by
  rw [matchSeg, Measure.map_apply (graph_meas _ _ _ _ _).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc]

private lemma block_mem (rev : Bool) (r a b x : ℝ) :
    x ∈ block rev r a b ↔ ∃ s ∈ Icc a b, x = loc rev r s := by
  constructor
  · intro h
    cases rev
    · exact ⟨x-r, by simp [block] at h; constructor <;> linarith, by simp [loc]⟩
    · exact ⟨r-x, by simp [block] at h; constructor <;> linarith, by simp [loc]⟩
  · rintro ⟨s,hs,rfl⟩
    cases rev <;> simp [block,loc] <;> constructor <;> linarith [hs.1,hs.2]

private def win (X : ℝ → ℝ) := {p : ℝ × ℝ | 0 ≤ X p.1 + X p.2}
private def loss (X : ℝ → ℝ) := {p : ℝ × ℝ | X p.1 + X p.2 < 0}

private def cuts (rev : Bool) (r t a b : ℝ) (X : ℝ → ℝ) :=
  {z : ℝ | z = a ∨ ∃ x ∈ Icc 0 a, ∃ y ∈ Icc 0 b, z = x + y ∧ X (loc rev r x) + X (loc rev t y) < 0}

private lemma cut_bound {rev : Bool} {r a x : ℝ} (hx : x ∈ Icc 0 a)
    {π : Measure (ℝ × ℝ)} (f : ℝ × ℝ → ℝ) (hf : Measurable f)
    (hm : π.map f ≤ seg rev r 0 a) :
    π (f ⁻¹' (block rev r x a)ᶜ) ≤ ENNReal.ofReal x := by
  refine (Measure.le_map_apply hf.aemeasurable _).trans ((hm _).trans ?_)
  rw [← seg_split rev r 0 x a hx.1 hx.2, Measure.add_apply]
  have he : seg rev r x a (block rev r x a)ᶜ = 0 := by
    have hs : MeasurableSet (block rev r x a) := by cases rev <;> exact measurableSet_Icc
    rw [seg, Measure.restrict_apply' hs, compl_inter_self, measure_empty]
  rw [he, add_zero]
  simpa [seg_size] using measure_mono (μ := seg rev r 0 x) (subset_univ ((block rev r x a)ᶜ))

private lemma upper {rev : Bool} {r t a b : ℝ} {X : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hX : AntitoneOn (X ∘ loc rev r) (Icc 0 a)) (hY : AntitoneOn (X ∘ loc rev t) (Icc 0 b))
    {π : Measure (ℝ × ℝ)}
    (hπ : IsQuantileMatching (block rev r 0 a) (block rev t 0 b) (min a b) π) :
    quantileWins X π ≤ sInf (cuts rev r t a b X) := by
  apply le_csInf (show (cuts rev r t a b X).Nonempty from ⟨a, .inl rfl⟩)
  intro z hz
  change (π (win X)).toReal ≤ z
  rcases hz with rfl | ⟨x,hx,y,hy,rfl,hbad⟩
  · have he := hπ.2.2
    rw [min_eq_left hab] at he
    have hle := (measure_mono (μ := π) (subset_univ (win X))).trans_eq he
    simpa [ENNReal.toReal_ofReal ha] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hs : win X ⊆ Prod.fst ⁻¹' (block rev r x a)ᶜ ∪ Prod.snd ⁻¹' (block rev t y b)ᶜ := by
    intro p hp
    by_contra hn
    have h₁ : p.1 ∈ block rev r x a := Classical.byContradiction fun h => hn (.inl h)
    have h₂ : p.2 ∈ block rev t y b := Classical.byContradiction fun h => hn (.inr h)
    obtain ⟨u,hu,he⟩ := (block_mem _ _ _ _ _).mp h₁
    obtain ⟨v,hv,he'⟩ := (block_mem _ _ _ _ _).mp h₂
    have h₃ := hX hx ⟨hx.1.trans hu.1,hu.2⟩ hu.1
    have h₄ := hY hy ⟨hy.1.trans hv.1,hv.2⟩ hv.1
    change 0 ≤ X p.1 + X p.2 at hp
    rw [he,he'] at hp
    exact hbad.not_ge (hp.trans (add_le_add h₃ h₄))
  have hh : π (win X) ≤ ENNReal.ofReal (x+y) := by
    rw [ENNReal.ofReal_add hx.1 hy.1]
    exact (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add
      (cut_bound hx Prod.fst measurable_fst hπ.1) (cut_bound hy Prod.snd measurable_snd hπ.2.1)))
  simpa [ENNReal.toReal_ofReal (add_nonneg hx.1 hy.1)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hh

private lemma win_block {rev : Bool} {r t a b : ℝ} {X : ℝ → ℝ}
    (hf : ((X ∘ loc rev r) '' Icc 0 a).Finite) (hab : a ≤ b)
    (W : ℝ) (hW : W ≤ a) (hb : ∀ z ∈ cuts rev r t a b X, W ≤ z) :
    matchSeg rev r t 0 W (loss X) = 0 ∧ ENNReal.ofReal W ≤ matchSeg rev r t 0 W (win X) := by
  let g := graph rev r t 0 W
  let L := (g ⁻¹' loss X) ∩ Icc 0 W
  have sep (s : ℝ) (hs : s ∈ L) (z : ℝ) (hz : z ∈ L)
      (he : (X ∘ loc rev r) s = (X ∘ loc rev r) z) : z ≤ s := by
    have hbad : X (loc rev r z) + X (loc rev t (W-z)) < 0 := by
      simpa [g,graph,loss] using hz.1
    have h := hb (s + (W-z)) (.inr ⟨s, ⟨hs.2.1, hs.2.2.trans hW⟩,
      W-z, ⟨sub_nonneg.mpr hz.2.2, by linarith [hz.2.1]⟩, rfl, by
        change X (loc rev r s) = X (loc rev r z) at he
        rw [he]; exact hbad⟩)
    linarith
  have hfin : L.Finite := by
    apply Set.Finite.of_finite_image (f := X ∘ loc rev r) (hf.subset (image_mono
      (show L ⊆ Icc 0 a from fun _ h => ⟨h.2.1,h.2.2.trans hW⟩)))
    exact fun x hx y hy he => le_antisymm (sep y hy x hx he.symm) (sep x hx y hy he)
  have hnull : volume L = 0 := hfin.countable.measure_zero _
  unfold matchSeg
  rw [(graph_meas rev r t 0 W).map_apply, (graph_meas rev r t 0 W).map_apply,
    Measure.restrict_apply' measurableSet_Icc, Measure.restrict_apply' measurableSet_Icc]
  refine ⟨hnull,?_⟩
  have sub : Icc 0 W ⊆ ((g ⁻¹' win X) ∩ Icc 0 W) ∪ L := by
    intro x hx
    rcases le_or_gt 0 (X (g x).1 + X (g x).2) with hw|hl
    · exact .inl ⟨hw,hx⟩
    · exact .inr ⟨hl,hx⟩
  have h := (measure_mono (μ := volume) sub).trans (measure_union_le _ _)
  rw [Real.volume_Icc, sub_zero, hnull, add_zero] at h
  exact h

private lemma optimal_blocks (rev : Bool) (r t a b : ℝ) (X : ℝ → ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hX : AntitoneOn (X ∘ loc rev r) (Icc 0 a)) (hY : AntitoneOn (X ∘ loc rev t) (Icc 0 b))
    (hf : ((X ∘ loc rev r) '' Icc 0 a).Finite) :
    ∃ π : Measure (ℝ × ℝ),
      IsQuantileMatching (block rev r 0 a) (block rev t 0 b) (min a b) π ∧
      (∀ π', IsQuantileMatching (block rev r 0 a) (block rev t 0 b) (min a b) π' →
        quantileWins X π' ≤ quantileWins X π) ∧
      ∃ ν, π = matchSeg rev r t 0 (quantileWins X π) + ν ∧
        matchSeg rev r t 0 (quantileWins X π) (loss X) = 0 ∧ ν (win X) = 0 ∧
        ν.map Prod.fst = seg rev r (quantileWins X π) a ∧
        ν.map Prod.snd ≤ seg rev t (quantileWins X π) b := by
  let T := cuts rev r t a b X
  have haT : a ∈ T := .inl rfl
  have hl : ∀ z ∈ T, 0 ≤ z := by
    rintro z (rfl|⟨x,hx,y,hy,rfl,_⟩)
    · exact ha
    · exact add_nonneg hx.1 hy.1
  let W := sInf T
  have hw : 0 ≤ W := le_csInf ⟨a,haT⟩ hl
  have hb : ∀ z ∈ T, W ≤ z := fun z hz => csInf_le ⟨0,hl⟩ hz
  have hwa := hb a haT
  let μ := matchSeg rev r t 0 W
  let ν := matchSeg rev r t W a
  have hs : seg rev t W a ≤ seg rev t W b := by
    apply Measure.restrict_mono_set
    intro x hx
    rw [block_mem] at hx ⊢
    obtain ⟨s,hs,he⟩ := hx
    exact ⟨s,⟨hs.1,hs.2.trans hab⟩,he⟩
  have hν : ν.map Prod.snd ≤ seg rev t W b := (marginals rev r t W a).2.trans_le hs
  have hp : IsQuantileMatching (block rev r 0 a) (block rev t 0 b) (min a b) (μ + ν) := by
    refine ⟨?_,?_,?_⟩
    · rw [Measure.map_add _ _ measurable_fst, (marginals rev r t 0 W).1, (marginals rev r t W a).1,
        seg_split _ _ _ _ _ hw hwa]
      exact le_rfl
    · rw [Measure.map_add _ _ measurable_snd, (marginals rev r t 0 W).2]
      exact (add_le_add le_rfl hν).trans_eq (seg_split _ _ _ _ _ hw (hwa.trans hab))
    · rw [Measure.add_apply, match_size, match_size, sub_zero, ← ENNReal.ofReal_add hw
        (sub_nonneg.mpr hwa), add_sub_cancel, min_eq_left hab]
  obtain ⟨hnull,hlo⟩ := win_block hf hab W hwa hb
  have hu := upper ha hab hX hY hp
  have hfin : (μ + ν) (win X) ≠ ⊤ := ne_top_of_le_ne_top
    (hp.2.2.trans_ne ENNReal.ofReal_ne_top) (measure_mono (subset_univ _))
  have hhi : (μ + ν) (win X) ≤ ENNReal.ofReal W := by
    have hh := ENNReal.ofReal_le_ofReal hu
    change ENNReal.ofReal ((μ + ν) (win X)).toReal ≤ _ at hh
    rwa [ENNReal.ofReal_toReal hfin] at hh
  have he : quantileWins X (μ + ν) = W := by
    have hh : (μ + ν) (win X) = ENNReal.ofReal W :=
      le_antisymm hhi (hlo.trans (le_add_right le_rfl))
    exact (congrArg ENNReal.toReal hh).trans (ENNReal.toReal_ofReal hw)
  have hz : ν (win X) = 0 := by
    apply le_antisymm _ (show 0 ≤ ν (win X) from bot_le)
    apply (ENNReal.add_le_add_iff_left (show ENNReal.ofReal W ≠ ⊤ from ENNReal.ofReal_ne_top)).mp
    rw [add_zero]
    exact (add_le_add hlo le_rfl).trans hhi
  refine ⟨μ+ν,hp,fun π' hp' => (upper ha hab hX hY hp').trans_eq he.symm,ν,?_⟩
  rw [he]
  exact ⟨rfl,hnull,hz,(marginals _ _ _ _ _).1,hν⟩

private lemma seg_x (a W : ℝ) : matchSeg false 0 a 0 W =
    (volume.restrict (Icc 0 W)).map (fun s => (s,a+W-s)) := by
  unfold matchSeg
  congr 1
  funext s; simp [graph,loc]; ring

private lemma seg_y (b W : ℝ) : matchSeg true b 1 0 W =
    (volume.restrict (Icc (b-W) b)).map (fun s => (s,1+b-W-s)) := by
  have e : volume.restrict (Icc (b-W) b) = (volume.restrict (Icc 0 W)).map (loc true b) := by
    rw [loc_map]; simp [seg,block]
  rw [e, Measure.map_map (by fun_prop) (loc_meas _ _)]
  unfold matchSeg
  congr 1
  funext s; simp [graph,loc]; ring

end

theorem solution (X Y : ℝ → ℝ) (hXmono : AntitoneOn X (Set.Icc 0 1)) (hXstep : IsStepOn01 X)
    (hYmono : MonotoneOn Y (Set.Icc 0 1)) (hYstep : IsStepOn01 Y) :
    (massNonneg X ≤ 1 - massNonneg X →
      ∃ π : Measure (ℝ × ℝ),
        IsQuantileMatching (Set.Icc 0 (massNonneg X)) (Set.Icc (massNonneg X) 1)
          (min (massNonneg X) (1 - massNonneg X)) π ∧
        (∀ π' : Measure (ℝ × ℝ),
          IsQuantileMatching (Set.Icc 0 (massNonneg X)) (Set.Icc (massNonneg X) 1)
            (min (massNonneg X) (1 - massNonneg X)) π' → quantileWins X π' ≤ quantileWins X π) ∧
        ∃ πloss : Measure (ℝ × ℝ),
          π = (volume.restrict (Set.Icc 0 (quantileWins X π))).map
                (fun s => (s, massNonneg X + quantileWins X π - s)) + πloss ∧
          (volume.restrict (Set.Icc 0 (quantileWins X π))).map
                (fun s => (s, massNonneg X + quantileWins X π - s)) {p | X p.1 + X p.2 < 0} = 0 ∧
          πloss {p | 0 ≤ X p.1 + X p.2} = 0 ∧
          πloss.map Prod.fst = volume.restrict (Set.Icc (quantileWins X π) (massNonneg X)) ∧
          πloss.map Prod.snd ≤ volume.restrict (Set.Icc (massNonneg X + quantileWins X π) 1)) ∧
    (massNeg Y ≤ 1 - massNeg Y →
      ∃ π : Measure (ℝ × ℝ),
        IsQuantileMatching (Set.Icc 0 (massNeg Y)) (Set.Icc (massNeg Y) 1)
          (min (massNeg Y) (1 - massNeg Y)) π ∧
        (∀ π' : Measure (ℝ × ℝ),
          IsQuantileMatching (Set.Icc 0 (massNeg Y)) (Set.Icc (massNeg Y) 1)
            (min (massNeg Y) (1 - massNeg Y)) π' → quantileWins Y π' ≤ quantileWins Y π) ∧
        ∃ πloss : Measure (ℝ × ℝ),
          π = (volume.restrict (Set.Icc (massNeg Y - quantileWins Y π) (massNeg Y))).map
                (fun s => (s, 1 + massNeg Y - quantileWins Y π - s)) + πloss ∧
          (volume.restrict (Set.Icc (massNeg Y - quantileWins Y π) (massNeg Y))).map
                (fun s => (s, 1 + massNeg Y - quantileWins Y π - s)) {p | Y p.1 + Y p.2 < 0} = 0 ∧
          πloss {p | 0 ≤ Y p.1 + Y p.2} = 0 ∧
          πloss.map Prod.fst = volume.restrict (Set.Icc 0 (massNeg Y - quantileWins Y π)) ∧
          πloss.map Prod.snd ≤ volume.restrict (Set.Icc (massNeg Y) (1 - quantileWins Y π))) := by
  constructor
  · let a := massNonneg X
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    intro hab
    change a ≤ 1 - a at hab
    have hx : AntitoneOn (X ∘ loc false 0) (Icc 0 a) := by
      simp only [loc,Bool.false_eq_true,if_false,zero_add,Function.comp_def]
      exact hXmono.mono (Icc_subset_Icc le_rfl (by linarith))
    have hy : AntitoneOn (X ∘ loc false a) (Icc 0 (1-a)) := by
      intro x hx y hy hxy
      simp only [Function.comp_apply,loc,Bool.false_eq_true,if_false]
      exact hXmono ⟨by linarith [hx.1],by linarith [hx.2]⟩
        ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)
    have hf : ((X ∘ loc false 0) '' Icc 0 a).Finite := by
      simp only [loc,Bool.false_eq_true,if_false,zero_add,Function.comp_def]
      exact hXstep.subset (image_mono (Icc_subset_Icc le_rfl (by linarith)))
    simpa only [seg,block,seg_x,win,loss,Bool.false_eq_true,if_false,zero_add,add_zero,
      add_sub_cancel,a] using optimal_blocks false 0 a a (1-a) X ha hab hx hy hf
  · let b := massNeg Y
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    intro hab
    change b ≤ 1 - b at hab
    have hx : AntitoneOn (Y ∘ loc true b) (Icc 0 b) := by
      intro x hx y hy hxy
      simp only [Function.comp_apply,loc,if_true]
      exact hYmono ⟨by linarith [hy.2],by linarith [hy.1]⟩
        ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)
    have hy : AntitoneOn (Y ∘ loc true 1) (Icc 0 (1-b)) := by
      intro x hx y hy hxy
      simp only [Function.comp_apply,loc,if_true]
      exact hYmono ⟨by linarith [hy.2],by linarith [hy.1]⟩
        ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)
    have hf : ((Y ∘ loc true b) '' Icc 0 b).Finite := by
      apply hYstep.subset
      rintro z ⟨x,hx,rfl⟩
      exact ⟨b-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,rfl⟩
    simpa only [seg,block,seg_y,win,loss,if_true,sub_zero,sub_self,sub_sub_cancel,b]
      using optimal_blocks true b 1 b (1-b) Y hb hab hx hy hf
