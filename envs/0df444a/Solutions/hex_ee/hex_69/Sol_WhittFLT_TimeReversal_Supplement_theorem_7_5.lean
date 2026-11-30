-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.theorem_7_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:57:18.902787+00:00
-- url     : https://prove2.me/submissions/9779f331-abcb-4864-b9c7-c1cdf38e2bfc

import Mathlib
import Definitions.hex_75.hex_c1.Def_WhittFLT_FirstPassage_FirstPassage
import Definitions.hex_01.hex_dc.Def_WhittFLT_FirstPassage_M1

open WhittFLT

open Set Filter Topology MeasureTheory
open WhittFLT.Composition
set_option maxHeartbeats 0

theorem solution (xs : ℕ → ℝ → ℝ) (x : ℝ → ℝ) (cs : ℕ → ℝ)
    (hxs : ∀ n, WhittFLT.FirstPassage.InE (xs n)) (hc : Tendsto cs atTop atTop)
    (hconv : WhittFLT.FirstPassage.M1Tendsto (fun n t => cs n * (xs n t - t)) x) :
    WhittFLT.FirstPassage.M1Tendsto
      (fun n t => cs n * (WhittFLT.FirstPassage.firstPassage (xs n) t - t)) (fun t => -x t) := by
        -- cadlag of a monotone right-continuous function
        have hmono_cadlag : ∀ f : ℝ → ℝ, Monotone f → (∀ t, ContinuousWithinAt f (Ici t) t) →
            IsCadlagOn (Ici 0) f := by
          intro f hf hr t ht
          refine ⟨(hr t).mono inter_subset_right, ?_⟩
          exact ⟨_, (Monotone.tendsto_nhdsLT hf t).mono_left (nhdsWithin_mono _ inter_subset_right)⟩
        have hfp_mono : ∀ y : ℝ → ℝ, WhittFLT.FirstPassage.InE y →
            Monotone (WhittFLT.FirstPassage.firstPassage y) := by
          intro y hy t t' htt'
          unfold WhittFLT.FirstPassage.firstPassage
          obtain ⟨s, hs, hts⟩ : ∃ s, 0 ≤ s ∧ t' < y s := by
            by_contra hcon
            push Not at hcon
            exact hy.2.1 ⟨t', by rintro _ ⟨s, hs, rfl⟩; exact hcon s hs⟩
          refine csInf_le_csInf ⟨0, fun s hs => hs.1⟩ ⟨s, hs, hts⟩ ?_
          intro s hs; exact ⟨hs.1, lt_of_le_of_lt htt' hs.2⟩
        have hfp_right : ∀ y : ℝ → ℝ, WhittFLT.FirstPassage.InE y → ∀ t,
            ContinuousWithinAt (WhittFLT.FirstPassage.firstPassage y) (Ici t) t := by
          intro y hy t
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have hne : {s | 0 ≤ s ∧ t < y s}.Nonempty := by
            by_contra hcon
            rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hcon
            exact hy.2.1 ⟨t, by rintro _ ⟨s, hs, rfl⟩; by_contra h; exact hcon s ⟨hs, lt_of_not_ge h⟩⟩
          obtain ⟨s, ⟨hs0, hs⟩, hslt⟩ := exists_lt_of_csInf_lt hne
            (lt_add_of_pos_right (sInf {s | 0 ≤ s ∧ t < y s}) hε)
          refine ⟨y s - t, sub_pos.2 hs, fun {t'} ht' hd => ?_⟩
          have h1 := hfp_mono y hy (show t ≤ t' from ht')
          have h2 : WhittFLT.FirstPassage.firstPassage y t' ≤ s := by
            apply csInf_le ⟨0, fun s hs => hs.1⟩
            refine ⟨hs0, ?_⟩
            rw [Real.dist_eq, abs_lt] at hd
            linarith [hd.2]
          rw [Real.dist_eq, abs_lt]
          unfold WhittFLT.FirstPassage.firstPassage at *
          constructor <;> linarith
        have hcad_fp : ∀ n, IsCadlagOn (Ici 0)
            (fun t => cs n * (WhittFLT.FirstPassage.firstPassage (xs n) t - t)) := by
          intro n t ht
          obtain ⟨h1, l, h2⟩ := hmono_cadlag _ (hfp_mono _ (hxs n)) (hfp_right _ (hxs n)) t ht
          refine ⟨(continuousWithinAt_const.mul (h1.sub continuousWithinAt_id)), cs n * (l - t), ?_⟩
          exact tendsto_const_nhds.mul (h2.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
        have hcad_neg : IsCadlagOn (Ici 0) (fun t => -x t) := by
          intro t ht
          obtain ⟨h1, l, h2⟩ := hconv.2.1 t ht
          exact ⟨h1.neg, -l, h2.neg⟩
        refine ⟨hcad_fp, hcad_neg, fun b hb hcb => ?_⟩
        have hcb' : ContinuousAt x b := by
          have : ContinuousAt (fun t => -(-x t)) b := hcb.neg
          simpa using this
        have hM := hconv.2.2
        have hcadx' : IsCadlagOn (Ici 0) x := hconv.2.1
        have hdense : ∀ p q : ℝ, 0 ≤ p → p < q → ∃ s ∈ Ioo p q, ContinuousWithinAt x (Ici 0) s := by
          intro p q hp hpq
          let U : ℕ → Set ℝ := fun k => Iio 0 ∪ {s | ∃ δ > 0, ∀ u ∈ Metric.ball s δ,
            ∀ v ∈ Metric.ball s δ, |x u - x v| < 1 / ((k:ℝ) + 1)}
          have hUo : ∀ k, IsOpen (U k) := by
            intro k
            refine IsOpen.union isOpen_Iio ?_
            rw [Metric.isOpen_iff]
            rintro s ⟨δ, hδ, hs⟩
            refine ⟨δ / 2, by linarith, fun s' hs' => ⟨δ / 2, by linarith, fun u hu v hv => ?_⟩⟩
            rw [Metric.mem_ball, Real.dist_eq] at hs' hu hv
            apply hs <;> rw [Metric.mem_ball, Real.dist_eq] <;>
              [exact lt_of_le_of_lt (abs_sub_le u s' s) (by linarith);
               exact lt_of_le_of_lt (abs_sub_le v s' s) (by linarith)]
          have hUd : ∀ k, Dense (U k) := by
            intro k
            rw [Metric.dense_iff]
            intro c r hr
            by_cases hc : c < 0
            · exact ⟨c, Metric.mem_ball_self hr, Or.inl hc⟩
            push Not at hc
            have hrc := (hcadx' c hc).1
            rw [Metric.continuousWithinAt_iff] at hrc
            have hk : (0:ℝ) < 1 / ((k:ℝ) + 1) / 2 := by positivity
            obtain ⟨η, hη, hη'⟩ := hrc _ hk
            set m := min η r with hm
            have hm0 : 0 < m := lt_min hη hr
            refine ⟨c + m / 2, ?_, Or.inr ⟨m / 2, by linarith, fun u hu v hv => ?_⟩⟩
            · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              constructor <;> linarith [min_le_right η r]
            · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu hv
              have hmη : m ≤ η := min_le_left η r
              have h1 := hη' (x := u) ⟨show (0:ℝ) ≤ u by linarith, show c ≤ u by linarith⟩
                (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              have h2 := hη' (x := v) ⟨show (0:ℝ) ≤ v by linarith, show c ≤ v by linarith⟩
                (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
              rw [Real.dist_eq] at h1 h2
              calc |x u - x v| ≤ |x u - x c| + |x v - x c| := by
                    rw [← abs_neg (x v - x c)]
                    exact le_trans (le_of_eq (by ring_nf)) (abs_add_le _ _)
                _ < _ := by linarith
          have hD := dense_iInter_of_isOpen_nat hUo hUd
          obtain ⟨s, hsI, hsU⟩ := hD.inter_open_nonempty (Ioo p q) isOpen_Ioo (nonempty_Ioo.mpr hpq)
          refine ⟨s, hsI, ContinuousAt.continuousWithinAt ?_⟩
          rw [Metric.continuousAt_iff]
          intro ε hε
          obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
          have hsk := mem_iInter.mp hsU k
          rcases hsk with hneg | ⟨δ, hδ, hδ'⟩
          · exact absurd (mem_Iio.mp hneg) (by linarith [hsI.1])
          refine ⟨δ, hδ, fun u hu => ?_⟩
          rw [Real.dist_eq]
          exact lt_trans (hδ' u hu s (Metric.mem_ball_self hδ)) hk
        have hbound : ∀ f : ℝ → ℝ, IsCadlagOn (Ici 0) f → ∀ B : ℝ, ∃ K, ∀ s ∈ Icc 0 B, |f s| ≤ K := by
          intro f hf B
          have := (isCompact_Icc (a := (0:ℝ)) (b := B)).induction_on
            (p := fun S => ∃ K, ∀ s ∈ S, |f s| ≤ K) ⟨0, fun s hs => absurd hs (notMem_empty s)⟩
            (fun S T hST ⟨K, hK⟩ => ⟨K, fun s hs => hK s (hST hs)⟩)
            (fun S T ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun s hs => by
              rcases hs with hs | hs
              · exact le_trans (hK s hs) (le_max_left _ _)
              · exact le_trans (hK' s hs) (le_max_right _ _)⟩)
            (by
              intro t ht
              obtain ⟨h1, l, h2⟩ := hf t ht.1
              have e1 : {s | |f s - f t| < 1} ∈ 𝓝[Ici 0 ∩ Ici t] t := by
                have := h1.preimage_mem_nhdsWithin (Metric.ball_mem_nhds (f t) one_pos)
                simpa [Metric.ball, Real.dist_eq] using this
              have e2 : {s | |f s - l| < 1} ∈ 𝓝[Ici 0 ∩ Iio t] t := by
                have := h2 (Metric.ball_mem_nhds l one_pos)
                simpa [Metric.ball, Real.dist_eq] using this
              refine ⟨{s | |f s - f t| < 1} ∪ {s | |f s - l| < 1}, ?_, ⟨max (|f t| + 1) (|l| + 1), ?_⟩⟩
              · have hU : Ici (0:ℝ) = (Ici 0 ∩ Ici t) ∪ (Ici 0 ∩ Iio t) := by
                  ext s; simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iio]; constructor
                  · intro hs; by_cases h : t ≤ s
                    · exact Or.inl ⟨hs, h⟩
                    · exact Or.inr ⟨hs, lt_of_not_ge h⟩
                  · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
                have : {s | |f s - f t| < 1} ∪ {s | |f s - l| < 1} ∈ 𝓝[Ici 0] t := by
                  rw [hU, nhdsWithin_union]
                  exact ⟨mem_of_superset e1 subset_union_left, mem_of_superset e2 subset_union_right⟩
                exact nhdsWithin_mono _ (fun s hs => hs.1) this
              · intro s hs
                rcases hs with hs | hs
                · have := abs_sub_abs_le_abs_sub (f s) (f t)
                  simp only [mem_setOf_eq] at hs
                  exact le_trans (by linarith) (le_max_left _ _)
                · have := abs_sub_abs_le_abs_sub (f s) l
                  simp only [mem_setOf_eq] at hs
                  exact le_trans (by linarith) (le_max_right _ _))
          exact this
        have hgbound : ∀ B : ℝ, ∃ K, 0 < K ∧ ∀ t ∈ Icc 0 B,
            |x t| ≤ K ∧ |WhittFLT.FirstPassage.leftLim0 x t| ≤ K := by
          have hll : ∀ t : ℝ, 0 < t → ∃ l, Tendsto x (𝓝[<] t) (𝓝 l) ∧
              WhittFLT.FirstPassage.leftLim0 x t = l := by
            intro t ht
            obtain ⟨_, l, hl⟩ := hcadx' t (le_of_lt ht)
            have heq : 𝓝[Ici 0 ∩ Iio t] t = 𝓝[<] t :=
              nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht))
            rw [heq] at hl
            refine ⟨l, hl, ?_⟩
            unfold WhittFLT.FirstPassage.leftLim0
            rw [if_neg (ne_of_gt ht)]
            exact leftLim_eq_of_tendsto hl
          intro B
          have hb0 : ∃ K, ∀ s ∈ Icc 0 B, |x s| ≤ K := by
            have := (isCompact_Icc (a := (0:ℝ)) (b := B)).induction_on
              (p := fun S => ∃ K, ∀ s ∈ S, |x s| ≤ K) ⟨0, fun s hs => absurd hs (notMem_empty s)⟩
              (fun S T hST ⟨K, hK⟩ => ⟨K, fun s hs => hK s (hST hs)⟩)
              (fun S T ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun s hs => by
                rcases hs with hs | hs
                · exact le_trans (hK s hs) (le_max_left _ _)
                · exact le_trans (hK' s hs) (le_max_right _ _)⟩)
              (by
                intro t ht
                obtain ⟨h1, l, h2⟩ := hcadx' t ht.1
                have e1 : {s | |x s - x t| < 1} ∈ 𝓝[Ici 0 ∩ Ici t] t := by
                  have := h1.preimage_mem_nhdsWithin (Metric.ball_mem_nhds (x t) one_pos)
                  simpa [Metric.ball, Real.dist_eq] using this
                have e2 : {s | |x s - l| < 1} ∈ 𝓝[Ici 0 ∩ Iio t] t := by
                  have := h2 (Metric.ball_mem_nhds l one_pos)
                  simpa [Metric.ball, Real.dist_eq] using this
                refine ⟨{s | |x s - x t| < 1} ∪ {s | |x s - l| < 1}, ?_, ⟨max (|x t| + 1) (|l| + 1), ?_⟩⟩
                · have hU : Ici (0:ℝ) = (Ici 0 ∩ Ici t) ∪ (Ici 0 ∩ Iio t) := by
                    ext s; simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iio]; constructor
                    · intro hs; by_cases h : t ≤ s
                      · exact Or.inl ⟨hs, h⟩
                      · exact Or.inr ⟨hs, lt_of_not_ge h⟩
                    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
                  have : {s | |x s - x t| < 1} ∪ {s | |x s - l| < 1} ∈ 𝓝[Ici 0] t := by
                    rw [hU, nhdsWithin_union]
                    exact ⟨mem_of_superset e1 subset_union_left, mem_of_superset e2 subset_union_right⟩
                  exact nhdsWithin_mono _ (fun s hs => hs.1) this
                · intro s hs
                  rcases hs with hs | hs
                  · have := abs_sub_abs_le_abs_sub (x s) (x t)
                    simp only [mem_setOf_eq] at hs
                    exact le_trans (by linarith) (le_max_left _ _)
                  · have := abs_sub_abs_le_abs_sub (x s) l
                    simp only [mem_setOf_eq] at hs
                    exact le_trans (by linarith) (le_max_right _ _))
            exact this
          obtain ⟨K0, hK0⟩ := hb0
          refine ⟨|K0| + 1, by positivity, fun t ht => ⟨?_, ?_⟩⟩
          · linarith [hK0 t ht, le_abs_self K0]
          · rcases eq_or_lt_of_le ht.1 with h0 | h0
            · unfold WhittFLT.FirstPassage.leftLim0
              rw [if_pos h0.symm]; simp; positivity
            · obtain ⟨l, hl, hle⟩ := hll t h0
              rw [hle]
              have hev : ∀ᶠ s in 𝓝[<] t, |x s| ≤ K0 := by
                filter_upwards [Ioo_mem_nhdsLT h0] with s hs
                exact hK0 s ⟨hs.1.le, by linarith [hs.2, ht.2]⟩
              have : |l| ≤ K0 := le_of_tendsto hl.abs hev
              linarith [le_abs_self K0]
        have hgcont : ∀ b : ℝ, 0 < b → ContinuousAt x b → ∀ η > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → |t - b| < δ →
            |WhittFLT.FirstPassage.leftLim0 x t - x b| < η ∧ |x t - x b| < η := by
          have hll : ∀ t : ℝ, 0 < t → ∃ l, Tendsto x (𝓝[<] t) (𝓝 l) ∧
              WhittFLT.FirstPassage.leftLim0 x t = l := by
            intro t ht
            obtain ⟨_, l, hl⟩ := hcadx' t (le_of_lt ht)
            have heq : 𝓝[Ici 0 ∩ Iio t] t = 𝓝[<] t :=
              nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht))
            rw [heq] at hl
            refine ⟨l, hl, ?_⟩
            unfold WhittFLT.FirstPassage.leftLim0
            rw [if_neg (ne_of_gt ht)]
            exact leftLim_eq_of_tendsto hl
          intro b hb hcb η hη
          obtain ⟨δ0, hδ0, hδ0'⟩ := Metric.continuousAt_iff.mp hcb (η / 2) (by linarith)
          refine ⟨min δ0 b, lt_min hδ0 hb, fun t ht htb => ?_⟩
          have htb1 : |t - b| < δ0 := lt_of_lt_of_le htb (min_le_left _ _)
          have htb2 : |t - b| < b := lt_of_lt_of_le htb (min_le_right _ _)
          have htpos : 0 < t := by rw [abs_lt] at htb2; linarith [htb2.1]
          have hxt : |x t - x b| < η / 2 := by
            have := hδ0' (x := t) (by rw [Real.dist_eq]; exact htb1)
            rwa [Real.dist_eq] at this
          refine ⟨?_, by linarith⟩
          obtain ⟨l, hl, hle⟩ := hll t htpos
          rw [hle]
          have hev : ∀ᶠ s in 𝓝[<] t, |x s - x b| ≤ η / 2 := by
            have hball : Metric.ball b δ0 ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds
              (by rw [Metric.mem_ball, Real.dist_eq]; exact htb1)
            filter_upwards [mem_nhdsWithin_of_mem_nhds hball] with s hs
            have := hδ0' (x := s) hs
            rw [Real.dist_eq] at this
            exact this.le
          have : |l - x b| ≤ η / 2 :=
            le_of_tendsto ((hl.sub tendsto_const_nhds).abs) hev
          linarith
        have hrep : ∀ (B : ℝ) (f r u : ℝ → ℝ), 0 < B → WhittFLT.FirstPassage.IsParamRep B f r u →
            MonotoneOn r (Icc 0 1) ∧ r 0 = 0 ∧ r 1 = B ∧ u 1 = f B ∧
            ∀ τ ∈ Icc (0:ℝ) 1, r τ ∈ Icc 0 B ∧ ∃ α ∈ Icc (0:ℝ) 1,
              u τ = α * WhittFLT.FirstPassage.leftLim0 f (r τ) + (1 - α) * f (r τ) := by
          intro B f r u hB hR
          obtain ⟨_, _, himg, hle⟩ := hR
          have hmem : ∀ τ ∈ Icc (0:ℝ) 1, (r τ, u τ) ∈ WhittFLT.FirstPassage.completedGraph B f := by
            intro τ hτ; rw [← himg]; exact ⟨τ, hτ, rfl⟩
          have hmono : MonotoneOn r (Icc 0 1) := by
            intro s1 h1 s2 h2 h12
            rcases hle s1 h1 s2 h2 h12 with h | h
            · exact h.le
            · exact h.1.le
          have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
          have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
          have h0mem : ((0:ℝ), (0:ℝ)) ∈ WhittFLT.FirstPassage.completedGraph B f :=
            ⟨⟨le_refl _, hB.le⟩, 1, ⟨zero_le_one, le_refl _⟩, by simp [WhittFLT.FirstPassage.leftLim0]⟩
          have hBmem : (B, f B) ∈ WhittFLT.FirstPassage.completedGraph B f :=
            ⟨⟨hB.le, le_refl _⟩, 0, ⟨le_refl _, zero_le_one⟩, by simp⟩
          rw [← himg] at h0mem hBmem
          obtain ⟨s0, hs0, hs0e⟩ := h0mem
          obtain ⟨s1, hs1, hs1e⟩ := hBmem
          simp only [Prod.mk.injEq] at hs0e hs1e
          have hr0 : r 0 = 0 := by
            have a1 := hmono h00 hs0 hs0.1
            have a2 := (hmem 0 h00).1.1
            linarith [hs0e.1]
          have hr1 : r 1 = B := by
            have a1 := hmono hs1 h01 hs1.2
            have a2 := (hmem 1 h01).1.2
            linarith [hs1e.1]
          refine ⟨hmono, hr0, hr1, ?_, fun τ hτ => (hmem τ hτ)⟩
          have hg := hle s1 hs1 1 h01 hs1.2
          obtain ⟨_, α, hα, hu⟩ := hmem 1 h01
          simp only at hu hg
          rw [hs1e.1, hs1e.2, hr1] at hg
          rw [hr1] at hu
          rcases hg with hg | hg
          · exact absurd hg (lt_irrefl _)
          · have hg2 := hg.2
            set L := WhittFLT.FirstPassage.leftLim0 f B
            have e1 : u 1 - L = (1 - α) * (f B - L) := by rw [hu]; ring
            dsimp only at hg2
            rw [e1, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 1 - α by linarith [hα.2])] at hg2
            have e2 : α * |f B - L| ≤ 0 := by linarith
            have e3 : |α * (L - f B)| = 0 := by
              rw [abs_mul, abs_of_nonneg hα.1, abs_sub_comm]
              exact le_antisymm e2 (mul_nonneg hα.1 (abs_nonneg _))
            have e4 : α * (L - f B) = 0 := abs_eq_zero.1 e3
            rw [hu]; linarith [e4]
        have hmod : ∀ B : ℝ, 0 < B → ∀ η > 0, ∃ δ > 0, ∀ r u : ℝ → ℝ,
            WhittFLT.FirstPassage.IsParamRep B x r u →
            ∀ τ1 ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc (0:ℝ) 1, ∀ τ2 ∈ Icc (0:ℝ) 1, τ1 ≤ τ → τ ≤ τ2 →
              r τ2 - r τ1 < δ → min (u τ1) (u τ2) - η ≤ u τ ∧ u τ ≤ max (u τ1) (u τ2) + η := by
          have hpart : ∀ f : ℝ → ℝ, IsCadlagOn (Ici 0) f → ∀ a b ε : ℝ, 0 ≤ a → a ≤ b → 0 < ε →
              ∃ (m : ℕ) (r : ℕ → ℝ), r 0 = a ∧ r m = b ∧ (∀ i < m, r i < r (i+1)) ∧
                ∀ i < m, ∀ u ∈ Ico (r i) (r (i+1)), ∀ v ∈ Ico (r i) (r (i+1)), |f u - f v| < ε := by
            intro f hf a b ε ha hab hε
            let G : ℝ → Prop := fun t => ∃ (m : ℕ) (r : ℕ → ℝ), r 0 = a ∧ r m = t ∧
              (∀ i < m, r i < r (i+1)) ∧
                ∀ i < m, ∀ u ∈ Ico (r i) (r (i+1)), ∀ v ∈ Ico (r i) (r (i+1)), |f u - f v| < ε
            -- extending a good partition of [a,t] by a block [t,t') of small oscillation
            have hext : ∀ t t', G t → t < t' →
                (∀ u ∈ Ico t t', ∀ v ∈ Ico t t', |f u - f v| < ε) → G t' := by
              rintro t t' ⟨m, r, h0, hm, hmono, hosc⟩ htt' hblk
              refine ⟨m + 1, fun i => if i ≤ m then r i else t', ?_, ?_, ?_, ?_⟩
              · simp [h0]
              · simp
              · intro i hi
                by_cases h : i + 1 ≤ m
                · simp only [show i ≤ m by omega, h, if_true]; exact hmono i (by omega)
                · have hi' : i = m := by omega
                  subst hi'
                  simp [hm, htt']
              · intro i hi u hu v hv
                by_cases h : i + 1 ≤ m
                · simp only [show i ≤ m by omega, h, if_true] at hu hv
                  exact hosc i (by omega) u hu v hv
                · have hi' : i = m := by omega
                  subst hi'
                  simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hm] at hu hv
                  exact hblk u hu v hv
            let S : Set ℝ := {t | a ≤ t ∧ t ≤ b ∧ G t}
            have haS : a ∈ S := ⟨le_refl a, hab, 0, fun _ => a, rfl, rfl, fun i hi => absurd hi (by omega),
              fun i hi => absurd hi (by omega)⟩
            have hSb : BddAbove S := ⟨b, fun t ht => ht.2.1⟩
            set c := sSup S with hcdef
            have hac : a ≤ c := le_csSup hSb haS
            have hcb : c ≤ b := csSup_le ⟨a, haS⟩ (fun t ht => ht.2.1)
            have hcS : G c := by
              rcases hac.lt_or_eq with hlt | heq
              · obtain ⟨_, l, hl⟩ := hf c (mem_Ici.mpr (by linarith))
                have := hl (Metric.ball_mem_nhds l (half_pos hε))
                rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at this
                obtain ⟨η, hη, hη'⟩ := this
                obtain ⟨t, htS, htlt⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩
                  (show max (c - η) a < c from max_lt (by linarith) hlt)
                have htc : t ≤ c := le_csSup hSb htS
                rcases htc.lt_or_eq with htc' | htc'
                · apply hext t c htS.2.2 htc'
                  have hb : ∀ u ∈ Ico t c, |f u - l| < ε / 2 := by
                    intro u hu
                    have hmem : u ∈ Metric.ball c η ∩ (Ici 0 ∩ Iio c) := by
                      refine ⟨?_, ?_, hu.2⟩
                      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                        constructor <;> linarith [le_max_left (c - η) a, hu.1, hu.2]
                      · show (0:ℝ) ≤ u
                        linarith [le_max_right (c - η) a, hu.1]
                    have := hη' hmem
                    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at this
                    exact this
                  intro u hu v hv
                  have h1 := hb u hu
                  have h2 := hb v hv
                  have : |f u - f v| ≤ |f u - l| + |f v - l| := by
                    rw [← abs_neg (f v - l)]
                    exact le_trans (le_of_eq (by ring_nf)) (abs_add_le _ _)
                  linarith
                · rw [← htc']; exact htS.2.2
              · rw [← heq]; exact haS.2.2
            have hcb' : c = b := by
              by_contra hne
              have hlt : c < b := lt_of_le_of_ne hcb hne
              have hrc := (hf c (mem_Ici.mpr (by linarith))).1
              rw [Metric.continuousWithinAt_iff] at hrc
              obtain ⟨η, hη, hη'⟩ := hrc (ε / 2) (half_pos hε)
              set c' := min (c + η / 2) b
              have hcc' : c < c' := lt_min (by linarith) hlt
              have hGc' : G c' := by
                apply hext c c' hcS hcc'
                have hb : ∀ u ∈ Ico c c', |f u - f c| < ε / 2 := by
                  intro u hu
                  have := hη' (x := u) ⟨show (0:ℝ) ≤ u by linarith [hu.1], hu.1⟩ (by
                    rw [Real.dist_eq, abs_lt]
                    constructor <;> linarith [hu.1, hu.2, min_le_left (c + η / 2) b])
                  rw [Real.dist_eq] at this
                  exact this
                intro u hu v hv
                have h1 := hb u hu
                have h2 := hb v hv
                have : |f u - f v| ≤ |f u - f c| + |f v - f c| := by
                  rw [← abs_neg (f v - f c)]
                  exact le_trans (le_of_eq (by ring_nf)) (abs_add_le _ _)
                linarith
              have : c' ≤ c := le_csSup hSb ⟨by linarith, min_le_right _ _, hGc'⟩
              linarith
            rw [← hcb']
            exact hcS
          intro B hB η hη
          obtain ⟨m, t, ht0, htm, htinc, hosc⟩ := hpart x hcadx' 0 B (η / 2) le_rfl hB.le (by linarith)
          have htnn : ∀ i, i ≤ m → 0 ≤ t i := by
            intro i
            induction i with
            | zero => intro _; rw [ht0]
            | succ i ih => intro hi; linarith [ih (by omega), htinc i (by omega)]
          have hgap : ∀ k, k ≤ m → ∃ δ > 0, ∀ i < k, δ ≤ t (i+1) - t i := by
            intro k
            induction k with
            | zero => intro _; exact ⟨1, one_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
            | succ k ih =>
              intro hk
              obtain ⟨δ, hδ, hδ'⟩ := ih (by omega)
              refine ⟨min δ (t (k+1) - t k), lt_min hδ (by linarith [htinc k (by omega)]), fun i hi => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
              · exact (min_le_left _ _).trans (hδ' i h)
              · subst h; exact min_le_right _ _
          have hloc1 : ∀ s, 0 ≤ s → s < B → ∃ j < m, t j ≤ s ∧ s < t (j+1) := by
            intro s hs0 hsB
            classical
            have hex : ∃ k, s < t k := ⟨m, by rw [htm]; exact hsB⟩
            have hk : s < t (Nat.find hex) := Nat.find_spec hex
            have hkm : Nat.find hex ≤ m := Nat.find_min' hex (by rw [htm]; exact hsB)
            have hk0 : Nat.find hex ≠ 0 := by
              intro h; rw [h, ht0] at hk; linarith
            refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
            · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
              push Not at this; exact this
            · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hk
          have hloc2 : ∀ s, 0 < s → s ≤ B → ∃ j < m, t j < s ∧ s ≤ t (j+1) := by
            intro s hs0 hsB
            classical
            have hex : ∃ k, s ≤ t k := ⟨m, by rw [htm]; exact hsB⟩
            have hk : s ≤ t (Nat.find hex) := Nat.find_spec hex
            have hkm : Nat.find hex ≤ m := Nat.find_min' hex (by rw [htm]; exact hsB)
            have hk0 : Nat.find hex ≠ 0 := by
              intro h; rw [h, ht0] at hk; linarith
            refine ⟨Nat.find hex - 1, by omega, ?_, ?_⟩
            · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
              push Not at this; exact this
            · rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]; exact hk
          have hLlim : ∀ s : ℝ, 0 < s → Tendsto x (𝓝[<] s) (𝓝 (WhittFLT.FirstPassage.leftLim0 x s)) := by
            intro s hs
            obtain ⟨_, l, hl⟩ := hcadx' s (le_of_lt hs)
            have hfil : 𝓝[Ici 0 ∩ Iio s] s = 𝓝[<] s :=
              nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hs))
            rw [hfil] at hl
            have : WhittFLT.FirstPassage.leftLim0 x s = l := by
              unfold WhittFLT.FirstPassage.leftLim0
              rw [if_neg hs.ne']
              exact leftLim_eq_of_tendsto hl
            rw [this]; exact hl
          have hLbd : ∀ j < m, ∀ s, t j < s → s ≤ t (j+1) →
              |WhittFLT.FirstPassage.leftLim0 x s - x (t j)| ≤ η / 2 := by
            intro j hj s h1 h2
            have hs : 0 < s := by linarith [htnn j (by omega)]
            have hT := ((hLlim s hs).sub_const (x (t j))).abs
            apply le_of_tendsto hT
            filter_upwards [Ioo_mem_nhdsLT h1] with v hv
            exact (hosc j hj v ⟨hv.1.le, lt_of_lt_of_le hv.2 h2⟩ (t j) ⟨le_rfl, lt_of_lt_of_le h1 h2⟩).le
          have hseg : ∀ j < m, ∀ s, t j < s → s < t (j+1) → ∀ α ∈ Icc (0:ℝ) 1,
              |α * WhittFLT.FirstPassage.leftLim0 x s + (1 - α) * x s - x (t j)| ≤ η / 2 := by
            intro j hj s h1 h2 α hα
            have hL := hLbd j hj s h1 h2.le
            have hX := (hosc j hj s ⟨h1.le, h2⟩ (t j) ⟨le_rfl, lt_trans h1 h2⟩).le
            have e : α * WhittFLT.FirstPassage.leftLim0 x s + (1 - α) * x s - x (t j) =
                α * (WhittFLT.FirstPassage.leftLim0 x s - x (t j)) + (1 - α) * (x s - x (t j)) := by ring
            rw [e]
            have hα1 : 0 ≤ 1 - α := by linarith [hα.2]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg hα1]
            nlinarith [mul_le_mul_of_nonneg_left hL hα.1, mul_le_mul_of_nonneg_left hX hα1]
          have hord : ∀ L X a1 a2 : ℝ, a1 ∈ Icc (0:ℝ) 1 → a2 ∈ Icc (0:ℝ) 1 →
              |a1 * L + (1 - a1) * X - L| ≤ |a2 * L + (1 - a2) * X - L| → a2 ≤ a1 ∨ L - X = 0 := by
            intro L X a1 a2 h1 h2 h
            have e1 : a1 * L + (1 - a1) * X - L = (1 - a1) * (X - L) := by ring
            have e2 : a2 * L + (1 - a2) * X - L = (1 - a2) * (X - L) := by ring
            rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg (by linarith [h1.2] : (0:ℝ) ≤ 1 - a1),
              abs_of_nonneg (by linarith [h2.2] : (0:ℝ) ≤ 1 - a2)] at h
            by_cases hd : L - X = 0
            · exact Or.inr hd
            · left
              have hp : 0 < |X - L| := abs_pos.2 (by intro h'; apply hd; linarith)
              have := le_of_mul_le_mul_right h hp
              linarith
          have hcv : ∀ P d a b c lo hi : ℝ, (lo ≤ P + a * d ∧ P + a * d ≤ hi) →
              (lo ≤ P + b * d ∧ P + b * d ≤ hi) → ((a ≤ c ∧ c ≤ b) ∨ d = 0) →
              lo ≤ P + c * d ∧ P + c * d ≤ hi := by
            intro P d a b c lo hi ha hb h
            rcases h with ⟨h1, h2⟩ | h
            · rcases le_total 0 d with hd | hd
              · have := mul_le_mul_of_nonneg_right h1 hd
                have := mul_le_mul_of_nonneg_right h2 hd
                constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
              · have := mul_le_mul_of_nonpos_right h1 hd
                have := mul_le_mul_of_nonpos_right h2 hd
                constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
            · subst h; simp only [mul_zero, add_zero] at ha ⊢; exact ha
          have htri : ∀ a b c : ℝ, |a - c| ≤ |a - b| + |c - b| := by
            intro a b c; rw [abs_sub_comm c b]; exact abs_sub_le a b c
          obtain ⟨δ0, hδ0, hδ0'⟩ := hgap m le_rfl
          refine ⟨δ0, hδ0, fun r u hR τ1 hτ1 τ hτ τ2 hτ2 h12 h22 hδ => ?_⟩
          have hRg : ∀ σ ∈ Icc (0:ℝ) 1, r σ ∈ Icc 0 B ∧ ∃ α ∈ Icc (0:ℝ) 1,
              u σ = α * WhittFLT.FirstPassage.leftLim0 x (r σ) + (1 - α) * x (r σ) := by
            intro σ hσ
            have : (r σ, u σ) ∈ WhittFLT.FirstPassage.completedGraph B x := by
              rw [← hR.2.2.1]; exact ⟨σ, hσ, rfl⟩
            exact ⟨this.1, this.2⟩
          have hRle : ∀ σ1 ∈ Icc (0:ℝ) 1, ∀ σ2 ∈ Icc (0:ℝ) 1, σ1 ≤ σ2 → r σ1 ≤ r σ2 ∧
              (r σ1 = r σ2 → |u σ1 - WhittFLT.FirstPassage.leftLim0 x (r σ1)| ≤
                |u σ2 - WhittFLT.FirstPassage.leftLim0 x (r σ2)|) := by
            intro σ1 h1 σ2 h2 hle
            have := hR.2.2.2 σ1 h1 σ2 h2 hle
            rcases this with h | ⟨h, h'⟩
            · exact ⟨h.le, fun he => absurd he h.ne⟩
            · exact ⟨h.le, fun _ => h'⟩
          obtain ⟨⟨hs1a, hs1b⟩, α1, hα1, hu1⟩ := hRg τ1 hτ1
          obtain ⟨⟨hsa, hsb⟩, α, hα, hu⟩ := hRg τ hτ
          obtain ⟨⟨hs2a, hs2b⟩, α2, hα2, hu2⟩ := hRg τ2 hτ2
          have hr1 := hRle τ1 hτ1 τ hτ h12
          have hr2 := hRle τ hτ τ2 hτ2 h22
          set lo := min (u τ1) (u τ2) - η with hlo
          set hi := max (u τ1) (u τ2) + η with hhi
          have hin : ∀ w, (|w - u τ1| ≤ η ∨ |w - u τ2| ≤ η) → lo ≤ w ∧ w ≤ hi := by
            intro w hw
            rcases hw with hw | hw <;> rw [abs_le] at hw <;> constructor <;>
              linarith [min_le_left (u τ1) (u τ2), le_max_left (u τ1) (u τ2),
                min_le_right (u τ1) (u τ2), le_max_right (u τ1) (u τ2)]
          have hin1 : lo ≤ u τ1 ∧ u τ1 ≤ hi := hin _ (Or.inl (by simp; linarith))
          have hin2 : lo ≤ u τ2 ∧ u τ2 ≤ hi := hin _ (Or.inr (by simp; linarith))
          have hclX : ∀ s, r τ1 ≤ s → s < r τ2 → |x s - u τ1| ≤ η ∨ |x s - u τ2| ≤ η := by
            intro s hs1 hs2
            obtain ⟨j, hj, hjs, hsj⟩ := hloc1 s (by linarith) (by linarith)
            have hxs : |x s - x (t j)| < η / 2 := hosc j hj s ⟨hjs, hsj⟩ (t j) ⟨le_rfl, by linarith⟩
            by_cases hc : r τ2 < t (j+1)
            · right
              have := hseg j hj (r τ2) (by linarith) hc α2 hα2
              rw [← hu2] at this
              linarith [htri (x s) (x (t j)) (u τ2)]
            · left
              push Not at hc
              have htj : t j < r τ1 := by
                by_contra hh; push Not at hh
                linarith [hδ0' j hj]
              have := hseg j hj (r τ1) htj (by linarith) α1 hα1
              rw [← hu1] at this
              linarith [htri (x s) (x (t j)) (u τ1)]
          have hclL : ∀ s, r τ1 < s → s ≤ r τ2 → |WhittFLT.FirstPassage.leftLim0 x s - u τ1| ≤ η ∨
              |WhittFLT.FirstPassage.leftLim0 x s - u τ2| ≤ η := by
            intro s hs1 hs2
            obtain ⟨j, hj, hjs, hsj⟩ := hloc2 s (by linarith) (by linarith)
            have hL := hLbd j hj s hjs hsj
            by_cases hc : t j < r τ1
            · left
              have := hseg j hj (r τ1) hc (by linarith) α1 hα1
              rw [← hu1] at this
              linarith [htri (WhittFLT.FirstPassage.leftLim0 x s) (x (t j)) (u τ1)]
            · right
              push Not at hc
              have htj : r τ2 < t (j+1) := by
                by_contra hh; push Not at hh
                linarith [hδ0' j hj]
              have := hseg j hj (r τ2) (by linarith) htj α2 hα2
              rw [← hu2] at this
              linarith [htri (WhittFLT.FirstPassage.leftLim0 x s) (x (t j)) (u τ2)]
          set L := WhittFLT.FirstPassage.leftLim0 x (r τ) with hLdef
          set X := x (r τ) with hXdef
          have eu : u τ = X + α * (L - X) := by rw [hu]; ring
          have hX0 : ∀ w, (lo ≤ w ∧ w ≤ hi) → w = X → (lo ≤ X + 0 * (L - X) ∧ X + 0 * (L - X) ≤ hi) := by
            intro w hw he; rw [zero_mul, add_zero, ← he]; exact hw
          have hL1 : ∀ w, (lo ≤ w ∧ w ≤ hi) → w = L → (lo ≤ X + 1 * (L - X) ∧ X + 1 * (L - X) ≤ hi) := by
            intro w hw he; rw [show X + 1 * (L - X) = L by ring, ← he]; exact hw
          rw [eu]
          rcases hr1.1.lt_or_eq with h1' | h1' <;> rcases hr2.1.lt_or_eq with h2' | h2'
          · exact hcv X (L - X) 0 1 α lo hi (hX0 _ (hin _ (hclX (r τ) h1'.le h2')) rfl)
              (hL1 _ (hin _ (hclL (r τ) h1' h2'.le)) rfl) (Or.inl ⟨hα.1, hα.2⟩)
          · -- r τ = r τ2
            have hu2' : u τ2 = X + α2 * (L - X) := by rw [hu2, ← h2']; ring
            have ho := hord L X α α2 hα hα2 (by
              have := hr2.2 h2'
              rw [← h2'] at this
              rw [hu, hu2'] at *
              convert this using 2 <;> simp [hLdef, hXdef] <;> ring)
            refine hcv X (L - X) α2 1 α lo hi (by rw [← hu2']; exact hin2)
              (hL1 _ (hin _ (hclL (r τ) h1' h2'.le)) rfl) ?_
            rcases ho with ho | ho
            · exact Or.inl ⟨ho, hα.2⟩
            · exact Or.inr ho
          · -- r τ1 = r τ
            have hu1' : u τ1 = X + α1 * (L - X) := by rw [hu1, h1']; ring
            have ho := hord L X α1 α hα1 hα (by
              have := hr1.2 h1'
              rw [h1'] at this
              rw [hu, hu1'] at *
              convert this using 2 <;> simp [hLdef, hXdef] <;> ring)
            refine hcv X (L - X) 0 α1 α lo hi (hX0 _ (hin _ (hclX (r τ) h1'.le h2')) rfl)
              (by rw [← hu1']; exact hin1) ?_
            rcases ho with ho | ho
            · exact Or.inl ⟨hα.1, ho⟩
            · exact Or.inr ho
          · have hu1' : u τ1 = X + α1 * (L - X) := by rw [hu1, h1']; ring
            have hu2' : u τ2 = X + α2 * (L - X) := by rw [hu2, ← h2']; ring
            have ho1 := hord L X α1 α hα1 hα (by
              have := hr1.2 h1'
              rw [h1'] at this
              rw [hu, hu1'] at *
              convert this using 2 <;> simp [hLdef, hXdef] <;> ring)
            have ho2 := hord L X α α2 hα hα2 (by
              have := hr2.2 h2'
              rw [← h2'] at this
              rw [hu, hu2'] at *
              convert this using 2 <;> simp [hLdef, hXdef] <;> ring)
            refine hcv X (L - X) α2 α1 α lo hi (by rw [← hu2']; exact hin2) (by rw [← hu1']; exact hin1) ?_
            rcases ho1 with ho1 | ho1
            · rcases ho2 with ho2 | ho2
              · exact Or.inl ⟨ho2, ho1⟩
              · exact Or.inr ho2
            · exact Or.inr ho1
        have hreparam : ∀ (b : ℝ) (f R U φ : ℝ → ℝ) (σb : ℝ), σb ∈ Icc (0:ℝ) 1 →
            ContinuousOn R (Icc 0 1) → ContinuousOn U (Icc 0 1) →
            (fun s => (R s, U s)) '' Icc 0 σb = WhittFLT.FirstPassage.completedGraph b f →
            (∀ s1 ∈ Icc (0:ℝ) 1, ∀ s2 ∈ Icc (0:ℝ) 1, s1 ≤ s2 → s2 ≤ σb →
              WhittFLT.FirstPassage.graphLE f (R s1, U s1) (R s2, U s2)) →
            ContinuousOn φ (Icc 0 1) → MonotoneOn φ (Icc 0 1) → MapsTo φ (Icc 0 1) (Icc 0 1) →
            φ 0 = 0 → σb ≤ φ 1 →
            WhittFLT.FirstPassage.IsParamRep b f (fun s => R (min (φ s) σb)) (fun s => U (min (φ s) σb)) := by
          intro b f R U φ σb hσb hR hU himg hord hφc hφm hφmap hφ0 hφ1
          have hg : ContinuousOn (fun s => min (φ s) σb) (Icc 0 1) := ContinuousOn.inf hφc continuousOn_const
          have hgmap : MapsTo (fun s => min (φ s) σb) (Icc 0 1) (Icc 0 1) := by
            intro s hs
            exact ⟨le_min (hφmap hs).1 hσb.1, (min_le_right _ _).trans hσb.2⟩
          have hgimg : (fun s => min (φ s) σb) '' Icc 0 1 = Icc 0 σb := by
            ext t
            constructor
            · rintro ⟨s, hs, rfl⟩
              exact ⟨le_min (hφmap hs).1 hσb.1, min_le_right _ _⟩
            · intro ht
              have hivt := intermediate_value_Icc (zero_le_one' ℝ) hφc
              obtain ⟨s, hs, hst⟩ := hivt ⟨by rw [hφ0]; exact ht.1, ht.2.trans hφ1⟩
              exact ⟨s, hs, by simp only [hst]; exact min_eq_left ht.2⟩
          refine ⟨hR.comp hg hgmap, hU.comp hg hgmap, ?_, ?_⟩
          · rw [← himg, ← hgimg, image_image]
          · intro s1 hs1 s2 hs2 h12
            exact hord _ (hgmap hs1) _ (hgmap hs2)
              (min_le_min_right _ (hφm hs1 hs2 h12)) (min_le_right _ _)
        have hlimcore : ∀ (r u : ℝ → ℝ) (b B : ℝ), WhittFLT.FirstPassage.IsParamRep B x r u → 0 < b →
            b < B → ContinuousAt x b → ∀ τb : ℝ, τb = sSup {τ | τ ∈ Icc (0:ℝ) 1 ∧ r τ ≤ b} →
            τb ∈ Icc (0:ℝ) 1 ∧ r τb = b ∧ u τb = x b ∧ (∀ τ ∈ Icc (0:ℝ) 1, r τ ≤ b → τ ≤ τb) ∧
            (fun s => (r s, -u s)) '' Icc 0 τb = WhittFLT.FirstPassage.completedGraph b (fun t => -x t) ∧
            (∀ s1 ∈ Icc (0:ℝ) 1, ∀ s2 ∈ Icc (0:ℝ) 1, s1 ≤ s2 → s2 ≤ τb →
              WhittFLT.FirstPassage.graphLE (fun t => -x t) (r s1, -u s1) (r s2, -u s2)) := by
          intro r u b B hR hb hbB hcb τb hτb
          obtain ⟨hrmono, hr0, hr1, hu1, hrτ⟩ := hrep B x r u (by linarith) hR
          have hneg : ∀ t, WhittFLT.FirstPassage.leftLim0 (fun t => -x t) t =
              -(WhittFLT.FirstPassage.leftLim0 x t) := by
            intro t
            unfold WhittFLT.FirstPassage.leftLim0
            by_cases ht : t = 0
            · simp [ht]
            simp only [ht, if_false]
            by_cases hex : ∃ y, Tendsto x (𝓝[<] t) (𝓝 y)
            · obtain ⟨y, hy⟩ := hex
              rw [leftLim_eq_of_tendsto hy, leftLim_eq_of_tendsto hy.neg]
            · have hex' : ¬ ∃ y, Tendsto (fun t => -x t) (𝓝[<] t) (𝓝 y) := by
                rintro ⟨y, hy⟩
                exact hex ⟨-y, by simpa using hy.neg⟩
              rw [leftLim_eq_of_not_tendsto _ hex, leftLim_eq_of_not_tendsto _ hex']
          set S : Set ℝ := {τ | τ ∈ Icc (0:ℝ) 1 ∧ r τ ≤ b} with hS
          have h0S : (0:ℝ) ∈ S := ⟨⟨le_refl _, zero_le_one⟩, by rw [hr0]; exact hb.le⟩
          have hSbdd : BddAbove S := ⟨1, fun τ hτ => hτ.1.2⟩
          have hSclosed : IsClosed S := by
            have := ContinuousOn.preimage_isClosed_of_isClosed hR.1 isClosed_Icc (isClosed_Iic (a := b))
            simpa [hS, Set.preimage, Set.inter_def] using this
          have hτbS : τb ∈ S := by rw [hτb]; exact hSclosed.csSup_mem ⟨0, h0S⟩ hSbdd
          have hle : ∀ τ ∈ Icc (0:ℝ) 1, r τ ≤ b → τ ≤ τb := by
            intro τ hτ hrτ'
            rw [hτb]; exact le_csSup hSbdd ⟨hτ, hrτ'⟩
          have hτbI : τb ∈ Icc (0:ℝ) 1 := hτbS.1
          have hrτb : r τb = b := by
            have hsub := intermediate_value_Icc hτbI.2 (hR.1.mono (Icc_subset_Icc hτbI.1 (le_refl _)))
            obtain ⟨τ', hτ', hτ'eq⟩ := hsub ⟨hτbS.2, by rw [hr1]; exact hbB.le⟩
            have hτ'I : τ' ∈ Icc (0:ℝ) 1 := ⟨le_trans hτbI.1 hτ'.1, hτ'.2⟩
            have := hle τ' hτ'I (le_of_eq hτ'eq)
            have hEq : τ' = τb := le_antisymm this hτ'.1
            rw [← hEq]; exact hτ'eq
          have hLb : WhittFLT.FirstPassage.leftLim0 x b = x b := by
            unfold WhittFLT.FirstPassage.leftLim0
            simp only [hb.ne', if_false]
            exact leftLim_eq_of_tendsto (hcb.tendsto.mono_left nhdsWithin_le_nhds)
          have huτb : u τb = x b := by
            obtain ⟨_, α, hα, hu⟩ := hrτ τb hτbI
            rw [hu, hrτb, hLb]; ring
          refine ⟨hτbI, hrτb, huτb, hle, ?_, ?_⟩
          · ext ⟨t, z⟩
            constructor
            · rintro ⟨s, hs, hseq⟩
              have hsI : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, le_trans hs.2 hτbI.2⟩
              have hmem : (r s, u s) ∈ WhittFLT.FirstPassage.completedGraph B x := by
                rw [← hR.2.2.1]; exact ⟨s, hsI, rfl⟩
              obtain ⟨hrs, α, hα, hus⟩ := hmem
              simp only [Prod.mk.injEq] at hseq
              obtain ⟨rfl, rfl⟩ := hseq
              refine ⟨⟨hrs.1, ?_⟩, α, hα, ?_⟩
              · have := hrmono hsI hτbI hs.2
                simp only at this ⊢; linarith
              · simp only at hus ⊢
                rw [hneg, hus]; ring
            · rintro ⟨ht, α, hα, hz⟩
              simp only at ht hz
              have hmem : (t, -z) ∈ WhittFLT.FirstPassage.completedGraph B x := by
                refine ⟨⟨ht.1, le_trans ht.2 hbB.le⟩, α, hα, ?_⟩
                simp only
                rw [hz, hneg]; ring
              rw [← hR.2.2.1] at hmem
              obtain ⟨s, hsI, hseq⟩ := hmem
              simp only [Prod.mk.injEq] at hseq
              refine ⟨s, ⟨hsI.1, hle s hsI (by rw [hseq.1]; exact ht.2)⟩, ?_⟩
              simp only [Prod.mk.injEq]
              exact ⟨hseq.1, by rw [hseq.2]; ring⟩
          · intro s1 hs1 s2 hs2 h12 _
            have hg := hR.2.2.2 s1 hs1 s2 hs2 h12
            unfold WhittFLT.FirstPassage.graphLE at hg ⊢
            simp only at hg ⊢
            rw [hneg, hneg]
            have e1 : |-u s1 - -WhittFLT.FirstPassage.leftLim0 x (r s1)| =
                |u s1 - WhittFLT.FirstPassage.leftLim0 x (r s1)| := by
              rw [← abs_neg]; ring_nf
            have e2 : |-u s2 - -WhittFLT.FirstPassage.leftLim0 x (r s2)| =
                |u s2 - WhittFLT.FirstPassage.leftLim0 x (r s2)| := by
              rw [← abs_neg]; ring_nf
            rw [e1, e2]; exact hg
        have hprecore : ∀ (y : ℝ → ℝ) (c B b : ℝ) (r' u' : ℝ → ℝ), WhittFLT.FirstPassage.InE y → 0 < c →
            0 < B → 0 < b → WhittFLT.FirstPassage.IsParamRep B (fun t => c * (y t - t)) r' u' →
            ∀ m : ℝ → ℝ, m = (fun σ => sSup ((fun τ => r' τ + u' τ / c) '' Icc 0 σ)) →
            b < m 1 → WhittFLT.FirstPassage.firstPassage y b ≤ B →
            ∀ σb : ℝ, σb = sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ b} →
            σb ∈ Icc (0:ℝ) 1 ∧ m σb = b ∧ (∀ σ ∈ Icc (0:ℝ) 1, m σ ≤ b → σ ≤ σb) ∧
            (fun s => (m s, c * (r' s - m s))) '' Icc 0 σb =
              WhittFLT.FirstPassage.completedGraph b
                (fun t => c * (WhittFLT.FirstPassage.firstPassage y t - t)) ∧
            (∀ s1 ∈ Icc (0:ℝ) 1, ∀ s2 ∈ Icc (0:ℝ) 1, s1 ≤ s2 → s2 ≤ σb →
              WhittFLT.FirstPassage.graphLE (fun t => c * (WhittFLT.FirstPassage.firstPassage y t - t))
                (m s1, c * (r' s1 - m s1)) (m s2, c * (r' s2 - m s2))) := by
          intro y c B b r' u' hy hc hB hb hR m hm hm1 hFB σb hσb
          obtain ⟨hr'mono, hr'0, hr'1, hu'1, hr'τ⟩ := hrep B _ r' u' hB hR
          obtain ⟨hr'c, hu'c, himg, hord⟩ := hR
          set F := WhittFLT.FirstPassage.firstPassage y with hF
          set G : ℝ → ℝ := fun t => c * (F t - t) with hG
          set z : ℝ → ℝ := fun t => c * (y t - t) with hz
          set v : ℝ → ℝ := fun τ => r' τ + u' τ / c with hv
          have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
          have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
          have hne : ∀ t : ℝ, ({s | 0 ≤ s ∧ t < y s} : Set ℝ).Nonempty := by
            intro t
            have h := hy.2.1
            rw [not_bddAbove_iff] at h
            obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := h t
            exact ⟨s, hs, hlt⟩
          have hFle : ∀ t s : ℝ, 0 ≤ s → t < y s → F t ≤ s := fun t s hs h =>
            csInf_le ⟨0, fun _ h => h.1⟩ ⟨hs, h⟩
          have hleF : ∀ t a : ℝ, (∀ s, 0 ≤ s → t < y s → a ≤ s) → a ≤ F t := fun t a h =>
            le_csInf (hne t) (fun s hs => h s hs.1 hs.2)
          have hF0 : ∀ t, 0 ≤ F t := fun t => hleF t 0 (fun s hs _ => hs)
          have hFmono : Monotone F := by
            intro t t' htt'
            exact hleF t' (F t) (fun s hs h => hFle t s hs (lt_of_le_of_lt htt' h))
          have hu'0 : u' 0 = 0 := by
            have hmem : ((0:ℝ), (0:ℝ)) ∈ WhittFLT.FirstPassage.completedGraph B z :=
              ⟨⟨le_refl _, hB.le⟩, 1, ⟨zero_le_one, le_refl _⟩, by simp [WhittFLT.FirstPassage.leftLim0]⟩
            rw [← himg] at hmem
            obtain ⟨τ, hτ, hτe⟩ := hmem
            simp only [Prod.mk.injEq] at hτe
            have h := hord 0 h00 τ hτ hτ.1
            unfold WhittFLT.FirstPassage.graphLE at h
            simp only [hr'0, hτe.1, lt_irrefl, false_or, WhittFLT.FirstPassage.leftLim0, if_true,
              sub_zero, hτe.2, abs_zero] at h
            exact abs_nonpos_iff.mp h.2
          have hvc : ContinuousOn v (Icc 0 1) := hr'c.add (hu'c.div_const c)
          have hv0 : v 0 = 0 := by simp [hv, hr'0, hu'0]
          have hsub : ∀ σ ∈ Icc (0:ℝ) 1, Icc 0 σ ⊆ Icc (0:ℝ) 1 := fun σ hσ =>
            Icc_subset_Icc (le_refl _) hσ.2
          have hcpt : ∀ σ ∈ Icc (0:ℝ) 1, IsCompact (v '' Icc 0 σ) := fun σ hσ =>
            isCompact_Icc.image_of_continuousOn (hvc.mono (hsub σ hσ))
          have hmeq : ∀ σ, m σ = sSup (v '' Icc 0 σ) := fun σ => by rw [hm]
          have hvle : ∀ σ ∈ Icc (0:ℝ) 1, ∀ τ ∈ Icc 0 σ, v τ ≤ m σ := by
            intro σ hσ τ hτ
            rw [hmeq]
            exact le_csSup (hcpt σ hσ).bddAbove ⟨τ, hτ, rfl⟩
          have hmatt : ∀ σ ∈ Icc (0:ℝ) 1, ∃ τ ∈ Icc 0 σ, v τ = m σ := by
            intro σ hσ
            rw [hmeq]
            exact (hcpt σ hσ).sSup_mem ⟨v 0, 0, ⟨le_refl _, hσ.1⟩, rfl⟩
          have hmmono : ∀ σ ∈ Icc (0:ℝ) 1, ∀ σ' ∈ Icc (0:ℝ) 1, σ ≤ σ' → m σ ≤ m σ' := by
            intro σ hσ σ' hσ' h
            obtain ⟨τ, hτ, he⟩ := hmatt σ hσ
            rw [← he]
            exact hvle σ' hσ' τ ⟨hτ.1, hτ.2.trans h⟩
          have hm0 : m 0 = 0 := by
            obtain ⟨τ, hτ, he⟩ := hmatt 0 h00
            have : τ = 0 := le_antisymm hτ.2 hτ.1
            rw [← he, this, hv0]
          have hmge : ∀ σ ∈ Icc (0:ℝ) 1, 0 ≤ m σ := fun σ hσ => hm0 ▸ hmmono 0 h00 σ hσ hσ.1
          have hmc : ContinuousOn m (Icc 0 1) := by
            have hu := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hvc)
            rw [Metric.continuousOn_iff]
            intro σ hσ ε hε
            obtain ⟨δ, hδ, hδ'⟩ := hu (ε / 2) (by linarith)
            have key : ∀ a ∈ Icc (0:ℝ) 1, ∀ a' ∈ Icc (0:ℝ) 1, a ≤ a' → a' - a < δ → m a' - m a < ε := by
              intro a ha a' ha' haa' hd
              obtain ⟨τ, hτ, he⟩ := hmatt a' ha'
              rw [← he]
              by_cases hτa : τ ≤ a
              · have := hvle a ha τ ⟨hτ.1, hτa⟩
                linarith
              · push Not at hτa
                have hτI : τ ∈ Icc (0:ℝ) 1 := hsub a' ha' hτ
                have h1 := hδ' τ hτI a ha (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ.2])
                rw [Real.dist_eq, abs_lt] at h1
                have h2 := hvle a ha a ⟨ha.1, le_refl _⟩
                linarith [h1.2]
            refine ⟨δ, hδ, fun a ha hd => ?_⟩
            rw [Real.dist_eq] at hd ⊢
            rw [abs_lt] at hd ⊢
            rcases le_total a σ with h | h
            · have h1 := key a ha σ hσ h (by linarith)
              have h2 := hmmono a ha σ hσ h
              constructor <;> linarith
            · have h1 := key σ hσ a ha h (by linarith)
              have h2 := hmmono σ hσ a ha h
              constructor <;> linarith
          -- (P): exceeding the graph value at τ forces the passage time before r' τ
          have hP : ∀ τ ∈ Icc (0:ℝ) 1, ∀ t, t < v τ → F t ≤ r' τ := by
            intro τ hτ t ht
            obtain ⟨hrτ, α, hα, hu⟩ := hr'τ τ hτ
            set s := r' τ with hs
            have hconvx : ∀ A Bv : ℝ, t < α * A + (1 - α) * Bv → t < A ∨ t < Bv := by
              intro A Bv h
              by_contra hcon
              push Not at hcon
              nlinarith [hα.1, hα.2, hcon.1, hcon.2]
            have hvτ : v τ = α * (s + WhittFLT.FirstPassage.leftLim0 z s / c) + (1 - α) * y s := by
              simp only [hv]
              rw [hu]
              simp only [hz]
              field_simp
              ring
            rw [hvτ] at ht
            by_cases hs0 : s = 0
            · have hL : WhittFLT.FirstPassage.leftLim0 z s = 0 := by
                simp [WhittFLT.FirstPassage.leftLim0, hs0]
              rw [hL, hs0] at ht
              have hy0 : 0 ≤ y 0 := hy.2.2
              have ht' : t < (1 - α) * y 0 := by simpa using ht
              have : t < y 0 := by nlinarith [hα.1, hα.2]
              rw [hs0]
              exact hFle t 0 (le_refl _) this
            · have hspos : 0 < s := lt_of_le_of_ne hrτ.1 (Ne.symm hs0)
              have hL : WhittFLT.FirstPassage.leftLim0 z s = Function.leftLim z s := by
                simp [WhittFLT.FirstPassage.leftLim0, hs0]
              rw [hL] at ht
              by_cases hex : ∃ l, Tendsto z (𝓝[<] s) (𝓝 l)
              · obtain ⟨l, hl⟩ := hex
                rw [leftLim_eq_of_tendsto hl] at ht
                rcases hconvx _ _ ht with h | h
                · have hT : Tendsto (fun s' => s' + z s' / c) (𝓝[<] s) (𝓝 (s + l / c)) :=
                    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).add (hl.div_const c)
                  have hev := (hT.eventually_const_lt h).and (Ioo_mem_nhdsLT hspos)
                  obtain ⟨s', h1, h2⟩ := hev.exists
                  have hys : s' + z s' / c = y s' := by simp only [hz]; field_simp; ring
                  rw [hys] at h1
                  exact (hFle t s' h2.1.le h1).trans h2.2.le
                · exact hFle t s hrτ.1 h
              · rw [leftLim_eq_of_not_tendsto z hex] at ht
                have hys : s + z s / c = y s := by simp only [hz]; field_simp; ring
                rw [hys] at ht
                rcases hconvx _ _ ht with h | h <;> exact hFle t s hrτ.1 h
          -- (Q): before r' σ the path stays below m σ
          have hQ : ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, 0 ≤ s → s < r' σ → y s ≤ m σ := by
            intro σ hσ s hs hsr
            have hmem : (s, z s) ∈ WhittFLT.FirstPassage.completedGraph B z :=
              ⟨⟨hs, (hsr.le.trans (hr'τ σ hσ).1.2)⟩, 0, ⟨le_refl _, zero_le_one⟩, by ring⟩
            rw [← himg] at hmem
            obtain ⟨τ, hτ, hτe⟩ := hmem
            simp only [Prod.mk.injEq] at hτe
            have hτσ : τ ≤ σ := by
              by_contra h
              push Not at h
              have := hr'mono hσ hτ h.le
              linarith [hτe.1]
            have h1 := hvle σ hσ τ ⟨hτ.1, hτσ⟩
            have h2 : v τ = y s := by
              simp only [hv, hτe.1, hτe.2, hz]; field_simp; ring
            linarith
          have hFge : ∀ σ ∈ Icc (0:ℝ) 1, ∀ t, m σ ≤ t → r' σ ≤ F t := by
            intro σ hσ t ht
            refine hleF t (r' σ) (fun s hs hts => ?_)
            by_contra h
            push Not at h
            have := hQ σ hσ s hs h
            linarith
          have hFle' : ∀ σ ∈ Icc (0:ℝ) 1, ∀ t, t < m σ → F t ≤ r' σ := by
            intro σ hσ t ht
            obtain ⟨τ, hτ, he⟩ := hmatt σ hσ
            exact (hP τ (hsub σ hσ hτ) t (by rw [he]; exact ht)).trans (hr'mono (hsub σ hσ hτ) hσ hτ.2)
          have hFLbdd : ∀ t, BddAbove (F '' Iio t) := fun t =>
            ⟨F t, by rintro _ ⟨s, hs, rfl⟩; exact hFmono (le_of_lt hs)⟩
          have hLL : ∀ t, 0 < t → WhittFLT.FirstPassage.leftLim0 G t = c * (sSup (F '' Iio t) - t) := by
            intro t ht
            have h1 : WhittFLT.FirstPassage.leftLim0 G t = Function.leftLim G t := by
              simp [WhittFLT.FirstPassage.leftLim0, ht.ne']
            rw [h1]
            have h2 := hFmono.tendsto_nhdsLT t
            have h3 : Tendsto G (𝓝[<] t) (𝓝 (c * (sSup (F '' Iio t) - t))) :=
              tendsto_const_nhds.mul (h2.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
            exact leftLim_eq_of_tendsto h3
          have hLp : ∀ σ ∈ Icc (0:ℝ) 1, ∃ p, p ≤ r' σ ∧
              WhittFLT.FirstPassage.leftLim0 G (m σ) = c * (p - m σ) := by
            intro σ hσ
            rcases eq_or_lt_of_le (hmge σ hσ) with h | h
            · refine ⟨0, (hr'τ σ hσ).1.1, ?_⟩
              rw [← h]; simp [WhittFLT.FirstPassage.leftLim0]
            · refine ⟨sSup (F '' Iio (m σ)), ?_, hLL _ h⟩
              refine csSup_le (nonempty_Iio.image F) ?_
              rintro _ ⟨t', ht', rfl⟩
              exact hFle' σ hσ t' ht'
          -- the level set structure
          have hlev : ∀ t, 0 ≤ t → t < m 1 →
              sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t} ∈ Icc (0:ℝ) 1 ∧
              m (sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t}) = t ∧
              ∀ σ ∈ Icc (0:ℝ) 1, m σ ≤ t → σ ≤ sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t} := by
            intro t ht0 ht1
            set S := {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t} with hS
            have hSc : IsClosed S := hmc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
            have hSne : S.Nonempty := ⟨0, h00, by rw [hm0]; exact ht0⟩
            have hSb : BddAbove S := ⟨1, fun σ hσ => hσ.1.2⟩
            have hmem := hSc.csSup_mem hSne hSb
            have hmax : ∀ σ ∈ Icc (0:ℝ) 1, m σ ≤ t → σ ≤ sSup S := fun σ hσ h => le_csSup hSb ⟨hσ, h⟩
            refine ⟨hmem.1, ?_, hmax⟩
            have hiv := intermediate_value_Icc hmem.1.2 (hmc.mono (Icc_subset_Icc hmem.1.1 (le_refl _)))
            obtain ⟨σ, hσ, he⟩ := hiv ⟨hmem.2, ht1.le⟩
            have hσI : σ ∈ Icc (0:ℝ) 1 := ⟨hmem.1.1.trans hσ.1, hσ.2⟩
            have := hmax σ hσI he.le
            have : σ = sSup S := le_antisymm this hσ.1
            rw [← this, he]
          have hlevF : ∀ t, 0 ≤ t → t < m 1 →
              r' (sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t}) = F t := by
            intro t ht0 ht1
            obtain ⟨hI, he, hmax⟩ := hlev t ht0 ht1
            set s2 := sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t}
            refine le_antisymm (hFge s2 hI t he.le) ?_
            by_contra hcon
            push Not at hcon
            have hs2 : s2 < 1 := by
              rcases eq_or_lt_of_le hI.2 with h | h
              · rw [h] at he; linarith
              · exact h
            obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.mp hr'c s2 hI (F t - r' s2) (by linarith)
            set σ' := min 1 (s2 + δ / 2)
            have hσ'I : σ' ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by linarith [hI.1]), min_le_left _ _⟩
            have hσ'gt : s2 < σ' := lt_min hs2 (by linarith)
            have h1 := hδ' σ' hσ'I (by
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith [min_le_right 1 (s2 + δ / 2)])
            rw [Real.dist_eq, abs_lt] at h1
            have hmσ' : t < m σ' := by
              by_contra h
              push Not at h
              have := hmax σ' hσ'I h
              linarith
            have := hFle' σ' hσ'I t hmσ'
            linarith [h1.2]
          have hlow : ∀ t, 0 ≤ t → t < m 1 → ∃ σ1 ∈ Icc (0:ℝ) 1, m σ1 = t ∧ ∃ p, r' σ1 = p ∧
              WhittFLT.FirstPassage.leftLim0 G t = c * (p - t) := by
            intro t ht0 ht1
            rcases eq_or_lt_of_le ht0 with h | h
            · refine ⟨0, h00, by rw [hm0, h], 0, hr'0, ?_⟩
              rw [← h]; simp [WhittFLT.FirstPassage.leftLim0]
            set S1 := {σ | σ ∈ Icc (0:ℝ) 1 ∧ t ≤ m σ} with hS1
            have hSc : IsClosed S1 := hmc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
            have hSne : S1.Nonempty := ⟨1, h01, ht1.le⟩
            have hSb : BddBelow S1 := ⟨0, fun σ hσ => hσ.1.1⟩
            have hmem := hSc.csInf_mem hSne hSb
            set σ1 := sInf S1
            have hmin : ∀ σ ∈ Icc (0:ℝ) 1, σ < σ1 → m σ < t := by
              intro σ hσ hlt
              by_contra hc
              push Not at hc
              have := csInf_le hSb ⟨hσ, hc⟩
              linarith
            have hiv := intermediate_value_Icc hmem.1.1 (hmc.mono (Icc_subset_Icc (le_refl _) hmem.1.2))
            obtain ⟨σ, hσ, he⟩ := hiv ⟨by rw [hm0]; exact ht0, hmem.2⟩
            have hσI : σ ∈ Icc (0:ℝ) 1 := ⟨hσ.1, hσ.2.trans hmem.1.2⟩
            have heq : σ = σ1 := le_antisymm hσ.2 (csInf_le hSb ⟨hσI, he.ge⟩)
            have hm1t : m σ1 = t := by rw [← heq, he]
            have hσ1pos : 0 < σ1 := by
              rcases eq_or_lt_of_le hmem.1.1 with h' | h'
              · rw [← h', hm0] at hm1t; linarith
              · exact h'
            refine ⟨σ1, hmem.1, hm1t, sSup (F '' Iio t), ?_, hLL t h⟩
            refine le_antisymm ?_ ?_
            · by_contra hcon
              push Not at hcon
              obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.mp hr'c σ1 hmem.1
                (r' σ1 - sSup (F '' Iio t)) (by linarith)
              set σ := max 0 (σ1 - δ / 2)
              have hσI : σ ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hmem.1.2])⟩
              have hσlt : σ < σ1 := max_lt hσ1pos (by linarith)
              have h1 := hδ' σ hσI (by
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (σ1 - δ / 2)])
              rw [Real.dist_eq, abs_lt] at h1
              have hmσ := hmin σ hσI hσlt
              have h2 := hFge σ hσI (m σ) (le_refl _)
              have h3 : F (m σ) ≤ sSup (F '' Iio t) := le_csSup (hFLbdd t) ⟨m σ, hmσ, rfl⟩
              linarith [h1.1]
            · obtain ⟨p, hp, hpe⟩ := hLp σ1 hmem.1
              rw [hm1t, hLL t h] at hpe
              have : sSup (F '' Iio t) = p := by
                have := mul_left_cancel₀ hc.ne' hpe
                linarith
              rw [this]; exact hp
          obtain ⟨hbI, hbm, hbmax⟩ := hlev b hb.le hm1
          rw [← hσb] at hbI hbm hbmax
          refine ⟨hbI, hbm, hbmax, ?_, ?_⟩
          · ext ⟨t, w⟩
            constructor
            · rintro ⟨σ, hσ, he⟩
              simp only [Prod.mk.injEq] at he
              have hσI : σ ∈ Icc (0:ℝ) 1 := hsub σb hbI hσ
              obtain ⟨p, hp, hpe⟩ := hLp σ hσI
              have hq := hFge σ hσI (m σ) (le_refl _)
              refine ⟨⟨he.1 ▸ hmge σ hσI, he.1 ▸ hbm ▸ hmmono σ hσI σb hbI hσ.2⟩, ?_⟩
              rw [← he.1, ← he.2, hpe]
              simp only [hG]
              rcases eq_or_lt_of_le (hp.trans hq) with hpq | hpq
              · refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
                have : r' σ = F (m σ) := le_antisymm hq (hpq ▸ hp)
                rw [this]; ring
              · refine ⟨(F (m σ) - r' σ) / (F (m σ) - p), ⟨div_nonneg (by linarith) (by linarith),
                  div_le_one_of_le₀ (by linarith) (by linarith)⟩, ?_⟩
                have hne' : F (m σ) - p ≠ 0 := by linarith
                field_simp
                ring
            · rintro ⟨⟨ht0, htb⟩, α, hα, hw⟩
              have ht1 : t < m 1 := lt_of_le_of_lt htb hm1
              obtain ⟨σ1, hσ1I, hm1t, p, hp, hL⟩ := hlow t ht0 ht1
              obtain ⟨hI2, he2, hmax2⟩ := hlev t ht0 ht1
              have hF2 := hlevF t ht0 ht1
              set s2 := sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ t}
              have h12 : σ1 ≤ s2 := hmax2 σ1 hσ1I hm1t.le
              have hs2b : s2 ≤ σb := hbmax s2 hI2 (he2 ▸ htb)
              have hpF : p ≤ F t := by rw [← hp, ← hF2]; exact hr'mono hσ1I hI2 h12
              have hiv := intermediate_value_Icc h12 (hr'c.mono (Icc_subset_Icc hσ1I.1 hI2.2))
              obtain ⟨σ, hσ, he⟩ := hiv (show α * p + (1 - α) * F t ∈ Icc (r' σ1) (r' s2) by
                rw [hp, hF2]
                constructor <;> nlinarith [hα.1, hα.2])
              have hσI : σ ∈ Icc (0:ℝ) 1 := ⟨hσ1I.1.trans hσ.1, hσ.2.trans hI2.2⟩
              have hmσ : m σ = t := le_antisymm (he2 ▸ hmmono σ hσI s2 hI2 hσ.2)
                (hm1t ▸ hmmono σ1 hσ1I σ hσI hσ.1)
              refine ⟨σ, ⟨hσI.1, hσ.2.trans hs2b⟩, ?_⟩
              simp only [Prod.mk.injEq]
              refine ⟨hmσ, ?_⟩
              simp only at hw
              rw [hw, hL, he, hmσ]
              simp only [hG]
              ring
          · intro s1 hs1 s2 hs2 h12 hs2b
            have hle := hmmono s1 hs1 s2 hs2 h12
            unfold WhittFLT.FirstPassage.graphLE
            rcases eq_or_lt_of_le hle with heq | hlt
            · right
              refine ⟨heq, ?_⟩
              obtain ⟨p, hp, hpe⟩ := hLp s1 hs1
              simp only
              rw [← heq, hpe]
              have hr := hr'mono hs1 hs2 h12
              rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]
              nlinarith
            · left; exact hlt
        have hminty : ∀ κ : ℝ → ℝ, MonotoneOn κ (Icc 0 1) → (∀ σ ∈ Icc (0:ℝ) 1, 0 ≤ κ σ ∧ κ σ ≤ σ) →
            ∃ sg tu : ℝ → ℝ, ContinuousOn sg (Icc 0 1) ∧ ContinuousOn tu (Icc 0 1) ∧
              MonotoneOn sg (Icc 0 1) ∧ MonotoneOn tu (Icc 0 1) ∧ sg 0 = 0 ∧ tu 0 = 0 ∧ sg 1 = 1 ∧
              tu 1 = κ 1 ∧ ∀ s ∈ Icc (0:ℝ) 1, sg s ∈ Icc (0:ℝ) 1 ∧ 0 ≤ tu s ∧ tu s ≤ sg s ∧
                (∀ σ' ∈ Icc (0:ℝ) 1, σ' < sg s → κ σ' ≤ tu s) ∧
                (∀ σ' ∈ Icc (0:ℝ) 1, sg s < σ' → tu s ≤ κ σ') := by
          intro κ hκm hκb
          have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          have h11 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
          have hκ0 : κ 0 = 0 := le_antisymm (hκb 0 h00).2 (hκb 0 h00).1
          have hL1 : 1 ≤ 1 + κ 1 := by linarith [(hκb 1 h11).1]
          have hL2 : 1 + κ 1 ≤ 2 := by linarith [(hκb 1 h11).2]
          set L := 1 + κ 1 with hL
          have hL0 : 0 < L := by linarith
          let S : ℝ → Set ℝ := fun v => {σ | σ ∈ Icc (0:ℝ) 1 ∧ σ + κ σ ≤ v}
          let G : ℝ → ℝ := fun v => sSup (S v)
          have hSb : ∀ v, BddAbove (S v) := fun v => ⟨1, fun σ h => h.1.2⟩
          have h0S : ∀ v, 0 ≤ v → (0:ℝ) ∈ S v := fun v hv => ⟨h00, by rw [hκ0]; linarith⟩
          have hSne : ∀ v, 0 ≤ v → (S v).Nonempty := fun v hv => ⟨0, h0S v hv⟩
          have hG01 : ∀ v, 0 ≤ v → 0 ≤ G v ∧ G v ≤ 1 := fun v hv =>
            ⟨le_csSup (hSb v) (h0S v hv), csSup_le (hSne v hv) (fun σ h => h.1.2)⟩
          have hGle : ∀ v, 0 ≤ v → G v ≤ v := fun v hv =>
            csSup_le (hSne v hv) (fun σ h => by linarith [(hκb σ h.1).1, h.2])
          have hlo : ∀ v, 0 ≤ v → ∀ σ' ∈ Icc (0:ℝ) 1, σ' < G v → κ σ' ≤ v - G v := by
            intro v hv σ' hσ' hlt
            have key : ∀ σ'', σ' < σ'' → σ'' < G v → σ'' ≤ v - κ σ' := by
              intro σ'' h1 h2
              obtain ⟨σ, hσS, hσ⟩ := exists_lt_of_lt_csSup (hSne v hv) h2
              have : κ σ' ≤ κ σ := hκm hσ' hσS.1 (by linarith)
              linarith [hσS.2]
            have : G v ≤ v - κ σ' := by
              by_contra hcon
              push Not at hcon
              have ha : max σ' (v - κ σ') < G v := max_lt hlt hcon
              have := key ((max σ' (v - κ σ') + G v) / 2)
                (by linarith [le_max_left σ' (v - κ σ')]) (by linarith)
              linarith [le_max_right σ' (v - κ σ')]
            linarith
          have hhi : ∀ v, 0 ≤ v → ∀ σ' ∈ Icc (0:ℝ) 1, G v < σ' → v - G v ≤ κ σ' := by
            intro v hv σ' hσ' hlt
            have key : ∀ σ'', G v < σ'' → σ'' ≤ σ' → v - κ σ' < σ'' := by
              intro σ'' h1 h2
              have hσ''I : σ'' ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hG01 v hv).1], by linarith [hσ'.2]⟩
              have hnot : σ'' ∉ S v := fun h => absurd (le_csSup (hSb v) h) (not_le.2 h1)
              have h3 : v < σ'' + κ σ'' := by
                by_contra hc
                push Not at hc
                exact hnot ⟨hσ''I, hc⟩
              have : κ σ'' ≤ κ σ' := hκm hσ''I hσ' h2
              linarith
            have : v - κ σ' ≤ G v := by
              by_contra hcon
              push Not at hcon
              have ha : G v < min σ' (v - κ σ') := lt_min hlt hcon
              have := key ((min σ' (v - κ σ') + G v) / 2) (by linarith)
                (by linarith [min_le_left σ' (v - κ σ')])
              linarith [min_le_right σ' (v - κ σ')]
            linarith
          have hmono : ∀ v v', 0 ≤ v → v ≤ v' → G v ≤ G v' ∧ G v' - G v ≤ v' - v := by
            intro v v' hv hvv'
            have hv' : 0 ≤ v' := by linarith
            constructor
            · exact csSup_le_csSup (hSb v') (hSne v hv) (fun σ h => ⟨h.1, le_trans h.2 hvv'⟩)
            · by_contra hcon
              push Not at hcon
              have hlt : G v < G v' := by linarith
              have hσI : (G v + G v') / 2 ∈ Icc (0:ℝ) 1 :=
                ⟨by linarith [(hG01 v hv).1, (hG01 v' hv').1], by linarith [(hG01 v hv).2, (hG01 v' hv').2]⟩
              have h1 := hhi v hv _ hσI (by linarith)
              have h2 := hlo v' hv' _ hσI (by linarith)
              linarith
          have hG0 : G 0 = 0 := le_antisymm (hGle 0 le_rfl) (hG01 0 le_rfl).1
          have hGL : G L = 1 := le_antisymm (hG01 L hL0.le).2
            (le_csSup (hSb L) ⟨h11, le_of_eq hL.symm⟩)
          have hcont : ∀ f : ℝ → ℝ, (∀ s ∈ Icc (0:ℝ) 1, ∀ s' ∈ Icc (0:ℝ) 1, s ≤ s' →
              |f s' - f s| ≤ L * (s' - s)) → ContinuousOn f (Icc 0 1) := by
            intro f hf
            rw [Metric.continuousOn_iff]
            intro s hs ε hε
            refine ⟨ε / L, by positivity, fun s' hs' hd => ?_⟩
            rw [Real.dist_eq] at hd ⊢
            have hd' : L * |s' - s| < ε := by
              rw [lt_div_iff₀ hL0] at hd
              linarith [mul_comm L |s' - s|]
            rcases le_total s s' with h | h
            · have := hf s hs s' hs' h
              rw [abs_of_nonneg (sub_nonneg.2 h)] at hd'
              linarith
            · have := hf s' hs' s hs h
              rw [abs_of_nonpos (sub_nonpos.2 h)] at hd'
              rw [abs_sub_comm]
              linarith
          have hvI : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ s * L ∧ s * L ≤ L := fun s hs =>
            ⟨mul_nonneg hs.1 hL0.le, by nlinarith [hs.2]⟩
          have hstep : ∀ s ∈ Icc (0:ℝ) 1, ∀ s' ∈ Icc (0:ℝ) 1, s ≤ s' →
              G (s * L) ≤ G (s' * L) ∧ G (s' * L) - G (s * L) ≤ L * (s' - s) := by
            intro s hs s' hs' h
            have := hmono (s * L) (s' * L) (hvI s hs).1 (mul_le_mul_of_nonneg_right h hL0.le)
            exact ⟨this.1, by linarith [this.2]⟩
          refine ⟨fun s => G (s * L), fun s => s * L - G (s * L), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · apply hcont
            intro s hs s' hs' h
            have := hstep s hs s' hs' h
            rw [abs_of_nonneg (by linarith)]
            exact this.2
          · apply hcont
            intro s hs s' hs' h
            have := hstep s hs s' hs' h
            have hL' : 0 ≤ L * (s' - s) := mul_nonneg hL0.le (by linarith)
            rw [abs_le]
            constructor <;> nlinarith
          · intro s hs s' hs' h
            exact (hstep s hs s' hs' h).1
          · intro s hs s' hs' h
            have := hstep s hs s' hs' h
            show s * L - G (s * L) ≤ s' * L - G (s' * L)
            nlinarith
          · show G (0 * L) = 0
            rw [zero_mul, hG0]
          · show 0 * L - G (0 * L) = 0
            rw [zero_mul, hG0]; ring
          · show G (1 * L) = 1
            rw [one_mul, hGL]
          · show 1 * L - G (1 * L) = κ 1
            rw [one_mul, hGL, hL]; ring
          · intro s hs
            have hv := hvI s hs
            refine ⟨hG01 _ hv.1, ?_, ?_, fun σ' hσ' hlt => hlo _ hv.1 σ' hσ' hlt,
              fun σ' hσ' hlt => hhi _ hv.1 σ' hσ' hlt⟩
            · show 0 ≤ s * L - G (s * L)
              linarith [hGle _ hv.1]
            · show s * L - G (s * L) ≤ G (s * L)
              rcases lt_or_eq_of_le (hG01 _ hv.1).2 with hlt | heq
              · by_contra hcon
                push Not at hcon
                set g := G (s * L)
                have hg0 := (hG01 _ hv.1).1
                have hm : g < min 1 (s * L - g) := lt_min hlt (by linarith)
                have hσI : (g + min 1 (s * L - g)) / 2 ∈ Icc (0:ℝ) 1 :=
                  ⟨by linarith, by linarith [min_le_left 1 (s * L - g)]⟩
                have h1 := hhi _ hv.1 _ hσI (by linarith)
                have h2 := (hκb _ hσI).2
                linarith [min_le_right 1 (s * L - g)]
              · rw [heq]
                linarith [hv.2]
        have hkappa : ∀ (c ε K : ℝ) (r u r' u' : ℝ → ℝ), 0 < c → 0 < ε →
            ContinuousOn r (Icc 0 1) → ContinuousOn u (Icc 0 1) → ContinuousOn r' (Icc 0 1) →
            ContinuousOn u' (Icc 0 1) → MonotoneOn r (Icc 0 1) → MonotoneOn r' (Icc 0 1) →
            (∀ σ ∈ Icc (0:ℝ) 1, |u' σ - u σ| < ε ∧ |r' σ - r σ| < ε) → (∀ σ ∈ Icc (0:ℝ) 1, |u' σ| ≤ K) →
            ∀ m : ℝ → ℝ, m = (fun σ => sSup ((fun τ => r' τ + u' τ / c) '' Icc 0 σ)) →
            ∀ κ : ℝ → ℝ, κ = (fun σ => sSup {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ}) →
            ContinuousOn m (Icc 0 1) ∧
            (∀ σ ∈ Icc (0:ℝ) 1, u' σ ≤ c * (m σ - r' σ) ∧ c * (m σ - r' σ) ≤ K) ∧
            MonotoneOn κ (Icc 0 1) ∧
            ∀ σ ∈ Icc (0:ℝ) 1, 0 ≤ κ σ ∧ κ σ ≤ σ ∧ |u (κ σ) - c * (m σ - r' σ)| ≤ ε ∧
              r σ - r (κ σ) ≤ 2 * ε + 2 * K / c := by
          intro c ε K r u r' u' hc hε hr hu hr' hu' hrm hr'm hcl hK m hm κ hκ
          set v : ℝ → ℝ := fun τ => r' τ + u' τ / c with hv
          have hvc : ContinuousOn v (Icc 0 1) := hr'.add (hu'.div_const c)
          have hmσ : ∀ σ, m σ = sSup (v '' Icc 0 σ) := fun σ => by rw [hm]
          have hκσ : ∀ σ, κ σ = sSup {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ} :=
            fun σ => by rw [hκ]
          have hcv : ∀ τ σ, c * (v τ - r' σ) = c * (r' τ - r' σ) + u' τ := by
            intro τ σ; simp only [hv]; field_simp; ring
          have hmax : ∀ σ ∈ Icc (0:ℝ) 1, (∀ τ ∈ Icc 0 σ, v τ ≤ m σ) ∧ ∃ τ0 ∈ Icc 0 σ, v τ0 = m σ := by
            intro σ hσ
            have hsub : Icc 0 σ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
            have hcpt : IsCompact (v '' Icc 0 σ) := isCompact_Icc.image_of_continuousOn (hvc.mono hsub)
            have hne : (v '' Icc 0 σ).Nonempty := ⟨v 0, 0, ⟨le_rfl, hσ.1⟩, rfl⟩
            rw [hmσ]
            refine ⟨fun τ hτ => le_csSup hcpt.bddAbove ⟨τ, hτ, rfl⟩, ?_⟩
            obtain ⟨τ0, h1, h2⟩ := hcpt.sSup_mem hne
            exact ⟨τ0, h1, h2⟩
          have htil : ∀ σ ∈ Icc (0:ℝ) 1, (∀ τ ∈ Icc 0 σ, c * (r' τ - r' σ) + u' τ ≤ c * (m σ - r' σ)) ∧
              ∃ τ0 ∈ Icc 0 σ, c * (m σ - r' σ) = c * (r' τ0 - r' σ) + u' τ0 := by
            intro σ hσ
            obtain ⟨h1, τ0, hτ0, hτ0e⟩ := hmax σ hσ
            refine ⟨fun τ hτ => ?_, τ0, hτ0, ?_⟩
            · rw [← hcv]; exact mul_le_mul_of_nonneg_left (by linarith [h1 τ hτ]) hc.le
            · rw [← hcv, hτ0e]
          have hmc : ContinuousOn m (Icc 0 1) := by
            have huc := isCompact_Icc.uniformContinuousOn_of_continuous hvc
            rw [Metric.uniformContinuousOn_iff] at huc
            have key : ∀ η > 0, ∃ δ > 0, ∀ σ ∈ Icc (0:ℝ) 1, ∀ σ' ∈ Icc (0:ℝ) 1, σ ≤ σ' → σ' - σ < δ →
                m σ ≤ m σ' ∧ m σ' < m σ + η := by
              intro η hη
              obtain ⟨δ, hδ, hδ'⟩ := huc η hη
              refine ⟨δ, hδ, fun σ hσ σ' hσ' hle hlt => ?_⟩
              obtain ⟨_, τ0, hτ0, hτ0e⟩ := hmax σ hσ
              obtain ⟨hb', τ1, hτ1, hτ1e⟩ := hmax σ' hσ'
              constructor
              · rw [← hτ0e]; exact hb' τ0 ⟨hτ0.1, hτ0.2.trans hle⟩
              · rw [← hτ1e]
                by_cases h : τ1 ≤ σ
                · have := (hmax σ hσ).1 τ1 ⟨hτ1.1, h⟩; linarith
                · push Not at h
                  have hd := hδ' τ1 ⟨hτ1.1, hτ1.2.trans hσ'.2⟩ σ hσ
                    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hτ1.2])
                  rw [Real.dist_eq, abs_lt] at hd
                  have := (hmax σ hσ).1 σ ⟨hσ.1, le_rfl⟩
                  linarith [hd.2]
            rw [Metric.continuousOn_iff]
            intro σ hσ η hη
            obtain ⟨δ, hδ, hδ'⟩ := key η hη
            refine ⟨δ, hδ, fun σ' hσ' hd => ?_⟩
            rw [Real.dist_eq, abs_lt] at hd ⊢
            rcases le_total σ σ' with h | h
            · have := hδ' σ hσ σ' hσ' h (by linarith); constructor <;> linarith [this.1, this.2]
            · have := hδ' σ' hσ' σ hσ h (by linarith); constructor <;> linarith [this.1, this.2]
          have hτ0S : ∀ σ ∈ Icc (0:ℝ) 1, ∀ τ0 ∈ Icc 0 σ,
              c * (m σ - r' σ) = c * (r' τ0 - r' σ) + u' τ0 → c * (m σ - r' σ) - ε ≤ u τ0 := by
            intro σ hσ τ0 hτ0 he
            have hsub : Icc 0 σ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
            have h1 := hr'm (hsub hτ0) hσ hτ0.2
            have h2 : c * (r' τ0 - r' σ) ≤ 0 := by nlinarith
            have h3 := (hcl τ0 (hsub hτ0)).1
            rw [abs_lt] at h3
            linarith [h3.1, h3.2]
          have hS : ∀ σ ∈ Icc (0:ℝ) 1, κ σ ∈ {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ} ∧
              ∀ τ ∈ {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ}, τ ≤ κ σ := by
            intro σ hσ
            have hsub : Icc 0 σ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
            have hcl' : IsClosed {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ} :=
              (hu.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
            have hcpt : IsCompact {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ} :=
              isCompact_Icc.of_isClosed_subset hcl' (fun τ hτ => hτ.1)
            obtain ⟨_, τ0, hτ0, hτ0e⟩ := htil σ hσ
            have hne : ({τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ} : Set ℝ).Nonempty :=
              ⟨τ0, hτ0, hτ0S σ hσ τ0 hτ0 hτ0e⟩
            rw [hκσ]
            exact ⟨hcpt.sSup_mem hne, fun τ hτ => le_csSup hcpt.bddAbove hτ⟩
          refine ⟨hmc, fun σ hσ => ⟨?_, ?_⟩, ?_, fun σ hσ => ?_⟩
          · have := (htil σ hσ).1 σ ⟨hσ.1, le_rfl⟩; simpa using this
          · obtain ⟨_, τ0, hτ0, hτ0e⟩ := htil σ hσ
            have hsub : Icc 0 σ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
            have h1 := hr'm (hsub hτ0) hσ hτ0.2
            have h2 : c * (r' τ0 - r' σ) ≤ 0 := by nlinarith
            have h3 := (abs_le.1 (hK τ0 (hsub hτ0))).2
            linarith
          · intro σ1 hσ1 σ2 hσ2 h12
            obtain ⟨⟨hk1, hk1u⟩, _⟩ := hS σ1 hσ1
            by_cases hc2 : c * (m σ2 - r' σ2) - ε ≤ u (κ σ1)
            · exact (hS σ2 hσ2).2 _ ⟨⟨hk1.1, hk1.2.trans h12⟩, hc2⟩
            · push Not at hc2
              obtain ⟨_, τ0, hτ0, hτ0e⟩ := htil σ2 hσ2
              have hτ0σ1 : σ1 < τ0 := by
                by_contra hh
                push Not at hh
                have h1 := (htil σ1 hσ1).1 τ0 ⟨hτ0.1, hh⟩
                have h2 := hr'm hσ1 hσ2 h12
                have h3 : c * (r' τ0 - r' σ2) ≤ c * (r' τ0 - r' σ1) :=
                  mul_le_mul_of_nonneg_left (by linarith) hc.le
                linarith
              have := (hS σ2 hσ2).2 τ0 ⟨hτ0, hτ0S σ2 hσ2 τ0 hτ0 hτ0e⟩
              linarith [hk1.2]
          · obtain ⟨⟨hk, hku⟩, hkmax⟩ := hS σ hσ
            have hsub : Icc 0 σ ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hσ.2
            refine ⟨hk.1, hk.2, ?_, ?_⟩
            · rw [abs_le]
              refine ⟨by linarith, ?_⟩
              by_contra hcon
              push Not at hcon
              rcases eq_or_lt_of_le hk.2 with heq | hlt
              · have h1 := (htil σ hσ).1 σ ⟨hσ.1, le_rfl⟩
                have h3 := (hcl σ hσ).1
                rw [abs_lt] at h3
                rw [heq] at hcon
                simp at h1
                linarith [h3.1]
              · have hcw := hu (κ σ) (hsub hk)
                rw [Metric.continuousWithinAt_iff] at hcw
                obtain ⟨δ, hδ, hδ'⟩ := hcw (u (κ σ) - (c * (m σ - r' σ) - ε)) (by linarith)
                set τ := min σ (κ σ + δ / 2) with hτ
                have hτ1 : κ σ < τ := lt_min hlt (by linarith)
                have hτ2 : τ ≤ σ := min_le_left _ _
                have hτ3 : τ ≤ κ σ + δ / 2 := min_le_right _ _
                have hd := hδ' (x := τ) (hsub ⟨by linarith [hk.1], hτ2⟩)
                  (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
                rw [Real.dist_eq, abs_lt] at hd
                have := hkmax τ ⟨⟨by linarith [hk.1], hτ2⟩, by linarith [hd.1]⟩
                linarith
            · obtain ⟨_, τ0, hτ0, hτ0e⟩ := htil σ hσ
              have hτ0k := hkmax τ0 ⟨hτ0, hτ0S σ hσ τ0 hτ0 hτ0e⟩
              have h1 := hrm (hsub hτ0) (hsub hk) hτ0k
              have h2 := (hcl τ0 (hsub hτ0)).2
              have h3 := (hcl σ hσ).2
              rw [abs_lt] at h2 h3
              have h4 := (htil σ hσ).1 σ ⟨hσ.1, le_rfl⟩
              simp only [sub_self, mul_zero, zero_add] at h4
              have h5 := abs_le.1 (hK τ0 (hsub hτ0))
              have h6 := abs_le.1 (hK σ hσ)
              have h7 : c * (r' σ - r' τ0) ≤ 2 * K := by linarith
              have h8 : r' σ - r' τ0 ≤ 2 * K / c := by
                rw [le_div_iff₀ hc]; linarith
              linarith [h2.1, h2.2, h3.1, h3.2]
        have hcomb : ∀ α ∈ Icc (0:ℝ) 1, ∀ p q v η : ℝ, |p - v| < η → |q - v| < η →
            |α * p + (1 - α) * q - v| < η := by
          intro α hα p q v η hp hq
          have h1 : α * p + (1 - α) * q - v = α * (p - v) + (1 - α) * (q - v) := by ring
          rw [h1]
          have hα1 : 0 ≤ 1 - α := by linarith [hα.2]
          have h2 : |α * (p - v) + (1 - α) * (q - v)| ≤ α * |p - v| + (1 - α) * |q - v| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg hα1]
          have h3 : α * |p - v| ≤ α * η := mul_le_mul_of_nonneg_left hp.le hα.1
          have h4 : (1 - α) * |q - v| ≤ (1 - α) * η := mul_le_mul_of_nonneg_left hq.le hα1
          rcases eq_or_lt_of_le hα.1 with h0 | h0
          · have h5 : (1 - α) * |q - v| < (1 - α) * η := by
              rw [← h0]; simpa using hq
            linarith
          · have h5 : α * |p - v| < α * η := mul_lt_mul_of_pos_left hp h0
            linarith
        have hcombb : ∀ α ∈ Icc (0:ℝ) 1, ∀ p q K : ℝ, |p| ≤ K → |q| ≤ K → |α * p + (1 - α) * q| ≤ K := by
          intro α hα p q K hp hq
          rw [abs_le] at hp hq ⊢
          have hα1 : 0 ≤ 1 - α := by linarith [hα.2]
          constructor <;> nlinarith [mul_le_mul_of_nonneg_left hp.1 hα.1, mul_le_mul_of_nonneg_left hp.2 hα.1,
            mul_le_mul_of_nonneg_left hq.1 hα1, mul_le_mul_of_nonneg_left hq.2 hα1]
        intro e he
        obtain ⟨δJ, hδJ, hJ⟩ := hgcont b hb hcb' (e / 4) (by linarith)
        have hmin1 : 0 < min (δJ / 2) 1 := lt_min (half_pos hδJ) one_pos
        obtain ⟨b', hb'I, hb'c⟩ := hdense b (b + min (δJ / 2) 1) hb.le (by linarith)
        have hbb' : b < b' := hb'I.1
        have hb'pos : 0 < b' := by linarith
        have hb'cont : ContinuousAt x b' := hb'c.continuousAt (Ici_mem_nhds hb'pos)
        have hbb'2 : b' - b < δJ / 2 := by linarith [hb'I.2, min_le_left (δJ / 2) 1]
        obtain ⟨K, hK0, hK⟩ := hgbound b'
        obtain ⟨δm, hδm, hmodx⟩ := hmod b' hb'pos (e / 8) (by linarith)
        set T := min e δJ / 4 with hT
        have hT0 : 0 < T := by have := lt_min he hδJ; positivity
        have hTe : T ≤ e / 4 := by have := min_le_left e δJ; rw [hT]; linarith
        have hTJ : T < δJ := by have := min_le_right e δJ; rw [hT]; linarith
        set ε := min (min (e / 16) (T / 8)) (min (δm / 8) ((b' - b) / 8)) with hε
        have hε0 : 0 < ε := by
          have : 0 < b' - b := by linarith
          have := lt_min (lt_min (show 0 < e / 16 by linarith) (show 0 < T / 8 by linarith))
            (lt_min (show 0 < δm / 8 by linarith) (show 0 < (b' - b) / 8 by linarith))
          simpa [hε] using this
        have hε1 : ε ≤ e / 16 := le_trans (min_le_left _ _) (min_le_left _ _)
        have hε2 : ε ≤ T / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
        have hε3 : ε ≤ δm / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
        have hε4 : ε ≤ (b' - b) / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
        set K' := K + ε with hK'
        have hK'0 : 0 < K' := by linarith
        set D := min (min T δm) (b' - b) with hD
        have hD0 : 0 < D := by
          have : 0 < b' - b := by linarith
          have := lt_min (lt_min hT0 hδm) this
          simpa [hD] using this
        have hD1 : D ≤ T := le_trans (min_le_left _ _) (min_le_left _ _)
        have hD2 : D ≤ δm := le_trans (min_le_left _ _) (min_le_right _ _)
        have hD3 : D ≤ b' - b := min_le_right _ _
        filter_upwards [hM b' hb'pos hb'cont ε hε0, hc.eventually_ge_atTop (8 * K' / D + 1)] with n hn hcn
        obtain ⟨r', u', r, u, hR', hR, hclose⟩ := hn
        set c := cs n with hcdef
        have hc0 : 0 < c := by have : 0 < 8 * K' / D := by positivity
                               linarith
        have hKc : K' / c ≤ D / 8 := by
          rw [div_le_iff₀ hc0]
          have h1 : 8 * K' / D < c := by linarith
          rw [div_lt_iff₀ hD0] at h1
          nlinarith
        obtain ⟨hrmono, hr0, hr1, hu1, hrτ⟩ := hrep b' x r u hb'pos hR
        obtain ⟨hr'mono, hr'0, hr'1, hu'1, hr'τ⟩ := hrep b' _ r' u' hb'pos hR'
        have hubound : ∀ σ ∈ Icc (0:ℝ) 1, |u σ| ≤ K := by
          intro σ hσ
          obtain ⟨hrσ, α, hα, hu⟩ := hrτ σ hσ
          rw [hu]
          exact hcombb α hα _ _ K (hK _ hrσ).2 (hK _ hrσ).1
        have hu'bound : ∀ σ ∈ Icc (0:ℝ) 1, |u' σ| ≤ K' := by
          intro σ hσ
          have h1 := (hclose σ hσ).1
          have h2 := hubound σ hσ
          rw [abs_lt] at h1; rw [abs_le] at h2 ⊢
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        have hux : ∀ τ ∈ Icc (0:ℝ) 1, |r τ - b| < δJ → |u τ - x b| < e / 4 := by
          intro τ hτ hrb
          obtain ⟨hrσ, α, hα, hu⟩ := hrτ τ hτ
          rw [hu]
          exact hcomb α hα _ _ _ _ (hJ _ hrσ.1 hrb).1 (hJ _ hrσ.1 hrb).2
        set m : ℝ → ℝ := fun σ => sSup ((fun τ => r' τ + u' τ / c) '' Icc 0 σ) with hm
        set κ : ℝ → ℝ := fun σ => sSup {τ | τ ∈ Icc 0 σ ∧ c * (m σ - r' σ) - ε ≤ u τ} with hκdef
        obtain ⟨hmc, hũ, hκmono, hκ⟩ := hkappa c ε K' r u r' u' hc0 hε0 hR.1 hR.2.1 hR'.1 hR'.2.1
          hrmono hr'mono hclose hu'bound m rfl κ rfl
        obtain ⟨sg, tu, hsgc, htuc, hsgm, htum, hsg0, htu0, hsg1, htu1, hst⟩ :=
          hminty κ hκmono (fun σ hσ => ⟨(hκ σ hσ).1, (hκ σ hσ).2.1⟩)
        have hũc : ContinuousOn (fun σ => c * (m σ - r' σ)) (Icc 0 1) :=
          continuousOn_const.mul (hmc.sub hR'.1)
        have h01 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
        have h00 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
        have hũabs : ∀ σ ∈ Icc (0:ℝ) 1, |m σ - r' σ| ≤ K' / c := by
          intro σ hσ
          have h1 := hũ σ hσ
          have h2 := hu'bound σ hσ
          rw [abs_le] at h2
          have h3 : |c * (m σ - r' σ)| ≤ K' := abs_le.2 ⟨by linarith [h1.1, h2.1], h1.2⟩
          rw [abs_mul, abs_of_pos hc0] at h3
          rw [le_div_iff₀ hc0]; linarith [mul_comm c |m σ - r' σ|]
        have hR'' : WhittFLT.FirstPassage.IsParamRep b' (fun t => c * (xs n t - t)) r' u' := hR'
        have hu'1' : u' 1 = c * (xs n b' - b') := hu'1
        have hKcb : K' / c ≤ (b' - b) / 8 := le_trans hKc (by linarith)
        have hKcT : K' / c ≤ T / 8 := le_trans hKc (by linarith)
        have hKcδ : K' / c ≤ δm / 8 := le_trans hKc (by linarith)
        have hm1 : b < m 1 := by
          have h1 := (hũ 1 h01).1
          have h2 := hũabs 1 h01
          rw [abs_le] at h2
          linarith [h2.1, hr'1]
        have hFb : WhittFLT.FirstPassage.firstPassage (xs n) b ≤ b' := by
          apply csInf_le ⟨0, fun s hs => hs.1⟩
          refine ⟨hb'pos.le, ?_⟩
          have h2 := (abs_le.1 (hu'bound 1 h01)).1
          rw [hu'1'] at h2
          have h3 : -(K' / c) ≤ xs n b' - b' := by
            by_contra h; push Not at h
            have := mul_lt_mul_of_pos_left h hc0
            have hkc : c * (K' / c) = K' := mul_div_cancel₀ _ hc0.ne'
            linarith [mul_neg c (K'/c)]
          linarith
        obtain ⟨hσbI, hmσb, hσbchar, hpimg, hpord⟩ := hprecore (xs n) c b' b r' u' (hxs n) hc0 hb'pos hb hR''
          m rfl hm1 hFb _ rfl
        obtain ⟨hτbI, hrτb, huτb, hτbchar, hlimg, hlord⟩ := hlimcore r u b b' hR hb hbb' hcb' _ rfl
        set σb := sSup {σ | σ ∈ Icc (0:ℝ) 1 ∧ m σ ≤ b} with hσbdef
        set τb := sSup {τ | τ ∈ Icc (0:ℝ) 1 ∧ r τ ≤ b} with hτbdef
        -- r ≤ b on [0, τb], m ≤ b on [0, σb]
        have hrle : ∀ τ ∈ Icc (0:ℝ) 1, τ ≤ τb → r τ ≤ b := by
          intro τ hτ hle
          rw [← hrτb]; exact hrmono hτ hτbI hle
        have hmle : ∀ σ ∈ Icc (0:ℝ) 1, σ ≤ σb → m σ ≤ b := by
          intro σ hσ hle
          have : (m σ, c * (r' σ - m σ)) ∈ WhittFLT.FirstPassage.completedGraph b
              (fun t => c * (WhittFLT.FirstPassage.firstPassage (xs n) t - t)) := by
            rw [← hpimg]; exact ⟨σ, ⟨hσ.1, hle⟩, rfl⟩
          exact this.1.2
        -- r near points: continuity helpers
        have hnearL : ∀ σ ∈ Icc (0:ℝ) 1, 0 < σ → ∃ σ' ∈ Icc (0:ℝ) 1, σ' < σ ∧
            |r σ' - r σ| < ε ∧ |c * (m σ' - r' σ') - c * (m σ - r' σ)| < ε := by
          intro σ hσ hσ0
          obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.1 (hR.1 σ hσ) ε hε0
          obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.1 (hũc σ hσ) ε hε0
          set σ' := max 0 (σ - min δ1 δ2 / 2) with hσ'
          have hmn : 0 < min δ1 δ2 := lt_min hδ1 hδ2
          have hle1 : min δ1 δ2 ≤ δ1 := min_le_left _ _
          have hle2 : min δ1 δ2 ≤ δ2 := min_le_right _ _
          have hσ'0 : 0 ≤ σ' := le_max_left _ _
          have hσ'1 : σ - min δ1 δ2 / 2 ≤ σ' := le_max_right _ _
          have hσ'lt : σ' < σ := max_lt hσ0 (by linarith)
          have hσ'I : σ' ∈ Icc (0:ℝ) 1 := ⟨hσ'0, by linarith [hσ.2]⟩
          have hd : dist σ' σ < min δ1 δ2 := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          refine ⟨σ', hσ'I, hσ'lt, ?_, ?_⟩
          · have := h1 hσ'I (lt_of_lt_of_le hd hle1); rwa [Real.dist_eq] at this
          · have := h2 hσ'I (lt_of_lt_of_le hd hle2); rwa [Real.dist_eq] at this
        have hnearR : ∀ σ ∈ Icc (0:ℝ) 1, σ < 1 → ∃ σ' ∈ Icc (0:ℝ) 1, σ < σ' ∧
            |r σ' - r σ| < ε ∧ |c * (m σ' - r' σ') - c * (m σ - r' σ)| < ε := by
          intro σ hσ hσ1
          obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousWithinAt_iff.1 (hR.1 σ hσ) ε hε0
          obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousWithinAt_iff.1 (hũc σ hσ) ε hε0
          set σ' := min 1 (σ + min δ1 δ2 / 2) with hσ'
          have hmn : 0 < min δ1 δ2 := lt_min hδ1 hδ2
          have hle1 : min δ1 δ2 ≤ δ1 := min_le_left _ _
          have hle2 : min δ1 δ2 ≤ δ2 := min_le_right _ _
          have hσ'0 : σ' ≤ 1 := min_le_left _ _
          have hσ'1 : σ' ≤ σ + min δ1 δ2 / 2 := min_le_right _ _
          have hσ'lt : σ < σ' := lt_min hσ1 (by linarith)
          have hσ'I : σ' ∈ Icc (0:ℝ) 1 := ⟨by linarith [hσ.1], hσ'0⟩
          have hd : dist σ' σ < min δ1 δ2 := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          refine ⟨σ', hσ'I, hσ'lt, ?_, ?_⟩
          · have := h1 hσ'I (lt_of_lt_of_le hd hle1); rwa [Real.dist_eq] at this
          · have := h2 hσ'I (lt_of_lt_of_le hd hle2); rwa [Real.dist_eq] at this
        have hκ0 : κ 0 = 0 := le_antisymm (hκ 0 h00).2.1 (hκ 0 h00).1
        -- the pointwise estimate along the Minty parametrization
        have hP : ∀ s ∈ Icc (0:ℝ) 1, r (sg s) - (3 * ε + 2 * K' / c) ≤ r (tu s) ∧ r (tu s) ≤ r (sg s) ∧
            |u (tu s) - c * (m (sg s) - r' (sg s))| ≤ 2 * ε + e / 8 := by
          intro s hs
          obtain ⟨hsgI, htu0', htusg, hlo, hhi⟩ := hst s hs
          have htuI : tu s ∈ Icc (0:ℝ) 1 := ⟨htu0', le_trans htusg hsgI.2⟩
          -- left point
          obtain ⟨σ1, hσ1I, hσ1le, hκ1, hr1, hũ1⟩ : ∃ σ1 ∈ Icc (0:ℝ) 1, σ1 ≤ sg s ∧ κ σ1 ≤ tu s ∧
              |r σ1 - r (sg s)| < ε ∧ |c * (m σ1 - r' σ1) - c * (m (sg s) - r' (sg s))| < ε := by
            rcases eq_or_lt_of_le hsgI.1 with h0 | h0
            · refine ⟨sg s, hsgI, le_refl _, ?_, by simpa using hε0, by simpa using hε0⟩
              rw [← h0, hκ0]; exact htu0'
            · obtain ⟨σ', hσ'I, hlt, h1, h2⟩ := hnearL (sg s) hsgI h0
              exact ⟨σ', hσ'I, hlt.le, hlo σ' hσ'I hlt, h1, h2⟩
          obtain ⟨σ2, hσ2I, hσ2le, hκ2, hr2, hũ2⟩ : ∃ σ2 ∈ Icc (0:ℝ) 1, sg s ≤ σ2 ∧ tu s ≤ κ σ2 ∧
              |r σ2 - r (sg s)| < ε ∧ |c * (m σ2 - r' σ2) - c * (m (sg s) - r' (sg s))| < ε := by
            rcases eq_or_lt_of_le hsgI.2 with h0 | h0
            · refine ⟨sg s, hsgI, le_refl _, ?_, by simpa using hε0, by simpa using hε0⟩
              rw [h0, ← htu1]; exact htum hs h01 hs.2
            · obtain ⟨σ', hσ'I, hlt, h1, h2⟩ := hnearR (sg s) hsgI h0
              exact ⟨σ', hσ'I, hlt.le, hhi σ' hσ'I hlt, h1, h2⟩
          obtain ⟨_, _, hu1, hr1'⟩ := hκ σ1 hσ1I
          obtain ⟨_, _, hu2, hr2'⟩ := hκ σ2 hσ2I
          have hκ1I : κ σ1 ∈ Icc (0:ℝ) 1 := ⟨(hκ σ1 hσ1I).1, le_trans (hκ σ1 hσ1I).2.1 hσ1I.2⟩
          have hκ2I : κ σ2 ∈ Icc (0:ℝ) 1 := ⟨(hκ σ2 hσ2I).1, le_trans (hκ σ2 hσ2I).2.1 hσ2I.2⟩
          have hrt1 : r (κ σ1) ≤ r (tu s) := hrmono hκ1I htuI hκ1
          have hrt2 : r (tu s) ≤ r (sg s) := hrmono htuI hsgI htusg
          have hrr2 : r (κ σ2) ≤ r σ2 := hrmono hκ2I hσ2I (hκ σ2 hσ2I).2.1
          rw [abs_lt] at hr1 hr2 hũ1 hũ2
          refine ⟨by linarith, hrt2, ?_⟩
          have hdiff : r (κ σ2) - r (κ σ1) < δm := by
            have : 2 * K' / c = 2 * (K' / c) := by ring
            linarith
          obtain ⟨hmodlo, hmodhi⟩ := hmodx r u hR (κ σ1) hκ1I (tu s) htuI (κ σ2) hκ2I hκ1 hκ2 hdiff
          rw [abs_le] at hu1 hu2 ⊢
          constructor
          · have := min_le_iff.mp (le_refl (min (u (κ σ1)) (u (κ σ2))))
            rcases this with h | h <;> linarith
          · have := le_max_iff.mp (le_refl (max (u (κ σ1)) (u (κ σ2))))
            rcases this with h | h <;> linarith
        -- κ at σb and the value there
        have hũσb : |c * (m σb - r' σb) - x b| < e / 4 + ε := by
          obtain ⟨hk0, hk1, hu1, hr1⟩ := hκ σb hσbI
          have hκI : κ σb ∈ Icc (0:ℝ) 1 := ⟨hk0, le_trans hk1 hσbI.2⟩
          have hrr : r (κ σb) ≤ r σb := hrmono hκI hσbI hk1
          have h1 := hũabs σb hσbI
          have h2 := (hclose σb hσbI).2
          rw [abs_le] at h1; rw [abs_lt] at h2
          have hrb : |r (κ σb) - b| < δJ := by
            rw [abs_lt]; constructor <;>
              · have : 2 * K' / c = 2 * (K' / c) := by ring
                linarith
          have := hux _ hκI hrb
          rw [abs_le] at hu1; rw [abs_lt] at this ⊢
          constructor <;> linarith
        have hτb1 : τb ≤ κ 1 := by
          by_contra hlt
          push Not at hlt
          obtain ⟨hk0, hk1, _, hr1⟩ := hκ 1 h01
          have hκI : κ 1 ∈ Icc (0:ℝ) 1 := ⟨hk0, hk1⟩
          have := hrle _ hκI hlt.le
          have : 2 * K' / c = 2 * (K' / c) := by ring
          linarith
        have hcadw := hcad_fp n
        refine ⟨fun s => m (min (sg s) σb), fun s => c * (r' (min (sg s) σb) - m (min (sg s) σb)),
          fun s => r (min (tu s) τb), fun s => -u (min (tu s) τb),
          ?_, ?_, ?_⟩
        · exact hreparam b _ m (fun s => c * (r' s - m s)) sg σb hσbI hmc
            (continuousOn_const.mul (hR'.1.sub hmc)) hpimg hpord hsgc hsgm
            (fun s hs => (hst s hs).1) hsg0 (by rw [hsg1]; exact hσbI.2)
        · exact hreparam b _ r (fun s => -u s) tu τb hτbI hR.1 hR.2.1.neg hlimg hlord htuc htum
            (fun s hs => ⟨(hst s hs).2.1, le_trans (hst s hs).2.2.1 (hst s hs).1.2⟩) htu0
            (by rw [htu1]; exact hτb1)
        intro s hs
        obtain ⟨hlo, hhi, hval⟩ := hP s hs
        obtain ⟨hsgI, htu0', htusg, _, _⟩ := hst s hs
        have htuI : tu s ∈ Icc (0:ℝ) 1 := ⟨htu0', le_trans htusg hsgI.2⟩
        have hK2 : 2 * K' / c = 2 * (K' / c) := by ring
        have hεe : ε ≤ e / 16 := hε1
        have hKe : K' / c ≤ e / 32 := by linarith
        have hεJ : ε < δJ / 8 := by linarith
        have hKJ : K' / c < δJ / 8 := by linarith
        have hab1 := hũabs (sg s) hsgI
        have hcl := (hclose (sg s) hsgI).2
        rw [abs_le] at hab1 hval; rw [abs_lt] at hcl
        show |c * (r' (min (sg s) σb) - m (min (sg s) σb)) - -u (min (tu s) τb)| < e ∧
          |m (min (sg s) σb) - r (min (tu s) τb)| < e
        rcases le_total (sg s) σb with h1 | h1 <;> rcases le_total (tu s) τb with h2 | h2
        · -- both before the cut
          rw [min_eq_left h1, min_eq_left h2]
          constructor
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_lt]; constructor <;> linarith
        · -- prelimit before, limit after
          rw [min_eq_left h1, min_eq_right h2, hrτb, huτb]
          have hrt : b ≤ r (tu s) := by rw [← hrτb]; exact hrmono hτbI htuI h2
          have hmb := hmle (sg s) hsgI h1
          have hrb : |r (tu s) - b| < δJ := by rw [abs_lt]; constructor <;> linarith
          have hx := hux _ htuI hrb
          rw [abs_lt] at hx
          constructor
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_lt]; constructor <;> linarith
        · -- prelimit after, limit before
          rw [min_eq_right h1, min_eq_left h2, hmσb]
          have hrt := hrle _ htuI h2
          have hrσ : r σb ≤ r (sg s) := hrmono hσbI hsgI h1
          have hab2 := hũabs σb hσbI
          have hcl2 := (hclose σb hσbI).2
          rw [abs_le] at hab2; rw [abs_lt] at hcl2
          have hrb : |r (tu s) - b| < δJ := by rw [abs_lt]; constructor <;> linarith
          have hx := hux _ htuI hrb
          have hy := hũσb
          rw [hmσb] at hy
          rw [abs_lt] at hx hy
          constructor
          · rw [abs_lt]; constructor <;> linarith
          · rw [abs_lt]; constructor <;> linarith
        · -- both after
          rw [min_eq_right h1, min_eq_right h2, hmσb, hrτb, huτb]
          have hy := hũσb
          rw [hmσb] at hy
          rw [abs_lt] at hy
          constructor
          · rw [abs_lt]; constructor <;> linarith
          · simpa using he
