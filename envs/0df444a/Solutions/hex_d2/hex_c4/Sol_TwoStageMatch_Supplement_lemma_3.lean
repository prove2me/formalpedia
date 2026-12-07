-- Prove2me | solution 1 for TwoStageMatch.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:06:46.106119+00:00
-- url     : https://prove2.me/submissions/c62a82c5-2de1-4f39-890a-addb8d161665

import Mathlib
import Definitions.hex_5d.hex_99.Def_TwoStageMatch_Algorithm1
import Definitions.hex_ab.hex_4d.Def_TwoStageMatch_Decomposition

namespace TwoStageMatch.Supplement

open Classical in
/-- **Lemma 3** (Feng, Niazadeh & Saberi, arXiv:2210.11648v1, p.20). In the structural
decomposition (Lemma 1), `c⁽ˡ⁾ = (|S⁽ˡ⁾| − |D⁽ˡ⁾|) / Σ_{j ∈ S⁽ˡ⁾} 1/w_j`.

Let `g` be differentiable, monotone and strictly convex, let all weights be positive and let `x*`
be an optimal solution of `𝒫^g`. For every level `l ≥ 1` of the decomposition (a connected
component `K` of `G′[D₁ \ D⁽⁰⁾, S \ S⁽⁰⁾]`) that contains a supply vertex, with
`S⁽ˡ⁾ = {j : j has level l}` and `D⁽ˡ⁾ = {i ∈ D₁ : i has level l}`,
`c⁽ˡ⁾ = (|S⁽ˡ⁾| − |D⁽ˡ⁾|) / Σ_{j ∈ S⁽ˡ⁾} 1/w_j`.

**Formalization Note.** Levels, `c⁽ˡ⁾` (`levelSlack`) and the level maps are the published
`TwoStageMatch.Decomposition`. A component without supply vertices (the case the published
Lemma 1 corrects) is excluded: there the formula reads `(0 − 1)/0` and is undefined. At level
`0`, `c⁽⁰⁾ = 0` and the formula does not hold in general, and the paper states the lemma for the
component levels `l ∈ [1 : L]` only (it is used for `l ∈ [L]` on pp.22 and ec12). -/
theorem lemma_3_p2o_stage3 {D₁ D₂ S : Type*} [Fintype D₁] [Fintype S] [DecidableEq D₁] [DecidableEq S]
    (I : Instance D₁ D₂ S) (g : ℝ → ℝ) (hgd : Differentiable ℝ g) (hgm : Monotone g)
    (hgc : StrictConvexOn ℝ Set.univ g) (hw : ∀ j, 0 < I.w j)
    (x : D₁ → S → ℝ) (hx : IsOptimal I g x)
    (K : (residualGraph x).ConnectedComponent) (hK : ∃ j, levelS x j = some K) :
    levelSlack I.w x (some K) =
      (((Finset.univ.filter fun j => levelS x j = some K).card : ℝ) -
          ((Finset.univ.filter fun i => levelD x i = some K).card : ℝ)) /
        ∑ j ∈ Finset.univ.filter (fun j => levelS x j = some K), 1 / I.w j := by
          have hgs : StrictMono (deriv g) := fun a b hab =>
            hgc.strictMonoOn_deriv (fun z _ => hgd z) (Set.mem_univ a) (Set.mem_univ b) hab
          have hg0 : ∀ z, 0 ≤ deriv g z := fun z => hgm.deriv_nonneg
          obtain ⟨hfeas, hmin⟩ := hx
          rw [isMinOn_iff] at hmin
          -- key derivative lemma
          have KL : ∀ (h : S → ℝ) (ε : ℝ), 0 < ε →
              (∀ t, 0 < t → t < ε → objective I g x ≤
                ∑ b, (1 / I.w b) * g (I.w b * (1 - load x b - t * h b))) →
              ∑ b, deriv g (I.w b * (1 - load x b)) * h b ≤ 0 := by
            intro h ε hε hle
            by_contra hpos
            push Not at hpos
            set F : ℝ → ℝ := fun t => ∑ b, (1 / I.w b) * g (I.w b * (1 - load x b - t * h b)) with hF
            have hF0 : F 0 = objective I g x := by
              simp only [hF, objective, load, zero_mul, sub_zero]
            have hD : HasDerivAt F (∑ b, (1 / I.w b) * (deriv g (I.w b * (1 - load x b - 0 * h b)) *
                (I.w b * (0 - (1 * h b))))) 0 := by
              apply HasDerivAt.fun_sum
              intro b _
              apply HasDerivAt.const_mul
              apply HasDerivAt.comp
              · exact (hgd _).hasDerivAt
              · apply HasDerivAt.const_mul
                exact ((hasDerivAt_const (0:ℝ) (1 - load x b)).sub ((hasDerivAt_id (0:ℝ)).mul_const (h b)))
            have hDv : (∑ b, (1 / I.w b) * (deriv g (I.w b * (1 - load x b - 0 * h b)) *
                (I.w b * (0 - (1 * h b))))) = - ∑ b, deriv g (I.w b * (1 - load x b)) * h b := by
              rw [← Finset.sum_neg_distrib]
              apply Finset.sum_congr rfl
              intro b _
              have := (hw b).ne'
              simp only [zero_mul, sub_zero, zero_sub, one_mul]
              field_simp
            rw [hDv] at hD
            have ht := hD.tendsto_slope_zero_right
            have hev : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t⁻¹ • (F (0 + t) - F 0) < 0 :=
              ht.eventually (gt_mem_nhds (by linarith))
            have hev2 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), t < ε :=
              nhdsWithin_le_nhds (gt_mem_nhds hε)
            have hev3 : ∀ᶠ t in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
            obtain ⟨t, h1, h2, h3⟩ := (hev.and (hev2.and hev3)).exists
            have := hle t h3 h2
            simp only [zero_add, smul_eq_mul] at h1
            have h4 : F t - F 0 < 0 := by
              by_contra hc
              push Not at hc
              have : 0 ≤ t⁻¹ * (F t - F 0) := mul_nonneg (inv_nonneg.mpr h3.le) hc
              linarith
            rw [hF0] at h4
            simp only [hF] at h4
            linarith
          have PL : ∀ (d : D₁ → S → ℝ) (ε : ℝ), 0 < ε →
              (∀ t, 0 < t → t < ε → IsFeasible I (fun a b => x a b + t * d a b)) →
              ∑ b, deriv g (I.w b * (1 - load x b)) * (∑ a, d a b) ≤ 0 := by
            intro d ε hε hf
            apply KL (fun b => ∑ a, d a b) ε hε
            intro t h1 h2
            have := hmin _ (hf t h1 h2)
            refine this.trans (le_of_eq ?_)
            unfold objective load
            apply Finset.sum_congr rfl
            intro b _
            congr 2
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            ring
          obtain ⟨hnn, hedge, hrow, hcol⟩ := hfeas
          have F1 : ∀ i j j', 0 < x i j' → I.E (Sum.inl i) j → load x j < 1 →
              deriv g (I.w j * (1 - load x j)) ≤ deriv g (I.w j' * (1 - load x j')) := by
            intro i j j' hpos hE hy
            by_cases hjj : j = j'
            · subst hjj; exact le_rfl
            have := PL (fun a b => if a = i then ((if b = j then 1 else 0) - (if b = j' then 1 else 0)) else 0)
              (min (x i j') (1 - load x j)) (lt_min hpos (by linarith)) (by
                intro t ht1 ht2
                have ht3 : t < x i j' := lt_of_lt_of_le ht2 (min_le_left _ _)
                have ht4 : t < 1 - load x j := lt_of_lt_of_le ht2 (min_le_right _ _)
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro a b
                  by_cases ha : a = i
                  · subst ha
                    by_cases hb : b = j
                    · subst hb; simp [hjj]; nlinarith [hnn a b]
                    · by_cases hb' : b = j'
                      · subst hb'; simp [hb]; linarith
                      · simp [hb, hb', hnn]
                  · simp [ha, hnn]
                · intro a b hab
                  by_cases ha : a = i
                  · subst ha
                    by_cases hb : b = j
                    · subst hb; exact absurd hE hab
                    · by_cases hb' : b = j'
                      · subst hb'; have := hedge a b hab; linarith
                      · simp [hb, hb', hedge a b hab]
                  · simp [ha, hedge a b hab]
                · intro a
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  by_cases ha : a = i
                  · simp [ha, Finset.sum_sub_distrib, hrow]
                  · simp [ha, hrow]
                · intro b
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  have hl : ∑ a, x a b = load x b := rfl
                  rw [hl]
                  by_cases hb : b = j
                  · subst hb; simp [hjj]; linarith
                  · by_cases hb' : b = j'
                    · subst hb'; simp [hb]; linarith [hcol b, show load x b ≤ 1 from hcol b]
                    · simp [hb, hb']; exact hcol b)
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
            rw [Finset.sum_congr rfl (fun b _ => mul_sub (deriv g (I.w b * (1 - load x b))) _ _),
              Finset.sum_sub_distrib] at this
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
            linarith
          have F2 : ∀ i j, ∑ b, x i b < 1 → I.E (Sum.inl i) j → load x j < 1 →
              deriv g (I.w j * (1 - load x j)) ≤ 0 := by
            intro i j hr hE hy
            have := PL (fun a b => if a = i then (if b = j then 1 else 0) else 0)
              (min (1 - ∑ b, x i b) (1 - load x j)) (lt_min (by linarith) (by linarith)) (by
                intro t ht1 ht2
                have ht3 : t < 1 - ∑ b, x i b := lt_of_lt_of_le ht2 (min_le_left _ _)
                have ht4 : t < 1 - load x j := lt_of_lt_of_le ht2 (min_le_right _ _)
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro a b
                  by_cases ha : a = i
                  · subst ha
                    by_cases hb : b = j
                    · subst hb; simp; nlinarith [hnn a b]
                    · simp [hb, hnn]
                  · simp [ha, hnn]
                · intro a b hab
                  by_cases ha : a = i
                  · subst ha
                    by_cases hb : b = j
                    · subst hb; exact absurd hE hab
                    · simp [hb, hedge a b hab]
                  · simp [ha, hedge a b hab]
                · intro a
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  by_cases ha : a = i
                  · subst ha; simp; linarith
                  · simp [ha, hrow]
                · intro b
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  have hl : ∑ a, x a b = load x b := rfl
                  rw [hl]
                  by_cases hb : b = j
                  · subst hb; simp; linarith
                  · simp [hb]; exact hcol b)
            simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
            exact this
          have hload_le : ∀ j, load x j ≤ 1 := hcol
          have hS0 : ∀ j, j ∉ S0 x → load x j < 1 := by
            intro j hj
            have : load x j ≠ 1 := by
              intro h; apply hj; simp [S0, h]
            exact lt_of_le_of_ne (hload_le j) this
          have hcpos : ∀ j, j ∉ S0 x → 0 < I.w j * (1 - load x j) := fun j hj =>
            mul_pos (hw j) (by linarith [hS0 j hj])
          have hE_of : ∀ i j, 0 < x i j → I.E (Sum.inl i) j := by
            intro i j h
            by_contra hc; have := hedge i j hc; linarith
          have C1 : ∀ i j, i ∉ D0 x → 0 < x i j → j ∉ S0 x := by
            intro i j hi hij hj
            apply hi
            simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨j, hj, hij⟩
          have C2 : ∀ i j, j ∉ S0 x → 0 < x i j → i ∉ D0 x := by
            intro i j hj hij hi
            simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            obtain ⟨j', hj', hij'⟩ := hi
            have h1 := F1 i j j' hij' (hE_of i j hij) (hS0 j hj)
            have h2 : load x j' = 1 := by
              simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hj'; exact hj'
            rw [h2, sub_self, mul_zero] at h1
            have := hgs (hcpos j hj)
            linarith
          have C3 : ∀ i j, i ∉ D0 x → 0 < x i j → ∑ b, x i b = 1 := by
            intro i j hi hij
            by_contra hne
            have hr : ∑ b, x i b < 1 := lt_of_le_of_ne (hrow i) hne
            have hj := C1 i j hi hij
            have h1 := F2 i j hr (hE_of i j hij) (hS0 j hj)
            have h2 := hgs (half_lt_self (hcpos j hj))
            have h3 := hg0 (I.w j * (1 - load x j) / 2)
            linarith
          have C4 : ∀ i j j', 0 < x i j → 0 < x i j' → j ∉ S0 x → j' ∉ S0 x →
              I.w j * (1 - load x j) = I.w j' * (1 - load x j') := by
            intro i j j' h h' hj hj'
            have h1 := F1 i j j' h' (hE_of i j h) (hS0 j hj)
            have h2 := F1 i j' j h (hE_of i j' h') (hS0 j' hj')
            exact hgs.injective (le_antisymm h1 h2)
          have hres_l : ∀ i, Sum.inl i ∈ residualVertices x → i ∉ D0 x := by
            intro i h
            rcases h with ⟨i', h1, h2⟩ | ⟨j, h1, _⟩
            · cases h1; exact h2
            · cases h1
          have hsadj : ∀ u v, (supportGraph x).Adj u v ↔ u ≠ v ∧
              ((∃ i j, u = Sum.inl i ∧ v = Sum.inr j ∧ 0 < x i j) ∨
               (∃ i j, v = Sum.inl i ∧ u = Sum.inr j ∧ 0 < x i j)) := by
            intro u v
            rw [supportGraph, SimpleGraph.fromRel_adj]
          have H_adj : ∀ i j (hi : i ∉ D0 x) (hj : j ∉ S0 x), 0 < x i j → levelD x i = levelS x j := by
            intro i j hi hj hij
            unfold levelD levelS
            rw [dif_neg hi, dif_neg hj]
            congr 1
            apply SimpleGraph.ConnectedComponent.sound
            apply SimpleGraph.Adj.reachable
            change (supportGraph x).Adj _ _
            rw [hsadj]
            exact ⟨by simp, Or.inl ⟨i, j, rfl, rfl, hij⟩⟩
          have hlevS : ∀ j, levelS x j = some K → ∃ hj : j ∉ S0 x,
              (residualGraph x).connectedComponentMk ⟨Sum.inr j, Or.inr ⟨j, rfl, hj⟩⟩ = K := by
            intro j h
            unfold levelS at h
            split_ifs at h with hj
            exact ⟨hj, Option.some_inj.mp h⟩
          have hlevD : ∀ i, levelD x i = some K → ∃ hi : i ∉ D0 x,
              (residualGraph x).connectedComponentMk ⟨Sum.inl i, Or.inl ⟨i, rfl, hi⟩⟩ = K := by
            intro i h
            unfold levelD at h
            split_ifs at h with hi
            exact ⟨hi, Option.some_inj.mp h⟩
          set c : S → ℝ := fun j => I.w j * (1 - load x j) with hc
          let φ : residualVertices x → ℝ := fun v =>
            Sum.elim (fun i => if h : ∃ j, 0 < x i j then c (Classical.choose h) else 0) c v.1
          have hadj : ∀ u v, (residualGraph x).Adj u v → φ u = φ v := by
            rintro ⟨u, hu⟩ ⟨v, hv⟩ h
            change (supportGraph x).Adj _ _ at h
            rw [hsadj] at h
            obtain ⟨_, ⟨i, j, rfl, rfl, hij⟩ | ⟨i, j, rfl, rfl, hij⟩⟩ := h
            · have hi := hres_l i hu
              have h0 : ∃ j, 0 < x i j := ⟨j, hij⟩
              show (if h : ∃ j, 0 < x i j then c (Classical.choose h) else 0) = c j
              rw [dif_pos h0]
              exact C4 i _ j (Classical.choose_spec h0) hij (C1 _ _ hi (Classical.choose_spec h0))
                (C1 _ _ hi hij)
            · have hi := hres_l i hv
              have h0 : ∃ j, 0 < x i j := ⟨j, hij⟩
              show c j = (if h : ∃ j, 0 < x i j then c (Classical.choose h) else 0)
              rw [dif_pos h0]
              exact (C4 i _ j (Classical.choose_spec h0) hij (C1 _ _ hi (Classical.choose_spec h0))
                (C1 _ _ hi hij)).symm
          have hreach : ∀ u v, (residualGraph x).Reachable u v → φ u = φ v := by
            intro u v ⟨p⟩
            induction p with
            | nil => rfl
            | cons h p ih => exact (hadj _ _ h).trans ih
          set j0 := hK.choose with hj0def
          have hj0 : levelS x j0 = some K := hK.choose_spec
          have hSK : ∀ j, levelS x j = some K → c j = c j0 := by
            intro j h
            obtain ⟨hj, hmk⟩ := hlevS j h
            obtain ⟨hj0', hmk0⟩ := hlevS j0 hj0
            have := hreach _ _ (SimpleGraph.ConnectedComponent.exact (hmk.trans hmk0.symm))
            exact this
          have hex : ∀ i, levelD x i = some K → ∃ j, 0 < x i j := by
            intro i h
            obtain ⟨hi, hmk⟩ := hlevD i h
            obtain ⟨hj0', hmk0⟩ := hlevS j0 hj0
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hmk.trans hmk0.symm)
            have hnil : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne
              (fun h => Sum.inl_ne_inr (congrArg Subtype.val h))
            have ha := p.adj_snd hnil
            change (supportGraph x).Adj _ _ at ha
            rw [hsadj] at ha
            obtain ⟨_, ⟨i', j, h1, _, hij⟩ | ⟨i', j, _, h1, _⟩⟩ := ha
            · cases h1; exact ⟨j, hij⟩
            · cases h1
          set SK := Finset.univ.filter fun j => levelS x j = some K with hSKdef
          set DK := Finset.univ.filter fun i => levelD x i = some K with hDKdef
          have hrowK : ∀ i, ∑ j ∈ SK, x i j = if levelD x i = some K then 1 else 0 := by
            intro i
            split_ifs with h
            · obtain ⟨j1, hj1⟩ := hex i h
              obtain ⟨hi, _⟩ := hlevD i h
              rw [← C3 i j1 hi hj1]
              apply Finset.sum_subset (Finset.subset_univ _)
              intro j _ hj
              by_contra hne
              have hpos : 0 < x i j := lt_of_le_of_ne (hnn i j) (Ne.symm hne)
              apply hj
              simp only [hSKdef, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← H_adj i j hi (C1 i j hi hpos) hpos]
              exact h
            · apply Finset.sum_eq_zero
              intro j hj
              simp only [hSKdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_contra hne
              have hpos : 0 < x i j := lt_of_le_of_ne (hnn i j) (Ne.symm hne)
              obtain ⟨hjS, _⟩ := hlevS j hj
              apply h
              rw [H_adj i j (C2 i j hjS hpos) hjS hpos]
              exact hj
          have hsumload : ∑ j ∈ SK, load x j = (DK.card : ℝ) := by
            unfold load
            rw [Finset.sum_comm]
            simp only [hrowK]
            rw [Finset.sum_boole]
          have hj0mem : j0 ∈ SK := by
            simp only [hSKdef, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj0
          have hpos : 0 < ∑ j ∈ SK, 1 / I.w j :=
            Finset.sum_pos (fun j _ => by have := hw j; positivity) ⟨j0, hj0mem⟩
          have hslack : levelSlack I.w x (some K) = c j0 := by
            simp only [levelSlack]
            rw [dif_pos hK]
          have hterm : ∀ j ∈ SK, 1 - load x j = c j0 * (1 / I.w j) := by
            intro j hj
            simp only [hSKdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have h1 := hSK j hj
            have := (hw j).ne'
            rw [← h1, hc]
            field_simp
          have hsum : ∑ j ∈ SK, (1 - load x j) = c j0 * ∑ j ∈ SK, 1 / I.w j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl hterm
          rw [Finset.sum_sub_distrib, hsumload] at hsum
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
          rw [hslack, eq_div_iff hpos.ne']
          linarith

end TwoStageMatch.Supplement

theorem solution : type_of% @TwoStageMatch.Supplement.lemma_3_p2o_stage3 := @TwoStageMatch.Supplement.lemma_3_p2o_stage3
