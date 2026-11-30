-- Prove2me | solution 1 for WhittFLT.TimeReversal.Supplement.theorem_2_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:36:04.986952+00:00
-- url     : https://prove2.me/submissions/055efbdf-a842-4315-923c-2e8aa8d6e324

import Mathlib
import Definitions.hex_03.hex_c8.Def_WhittFLT_TimeReversal_Supplement_PathSpace

open WhittFLT
open WhittFLT.TimeReversal
open WhittFLT.TimeReversal.Supplement

open Set Filter Topology MeasureTheory
open WhittFLT.Composition

theorem solution {S : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    (T : Set ℝ) (hT : T.OrdConnected) : PolishSpace (DPath T S) := by
      by_cases hsub : Subsingleton (DPath T S)
      · have := hsub
        have : Countable (DPath T S) := inferInstance
        have : DiscreteTopology (DPath T S) := inferInstance
        infer_instance
      have hSne : Nonempty S := by
        by_contra hS
        rw [not_nonempty_iff] at hS
        apply hsub
        exact ⟨fun x y => Subtype.ext (funext fun t => isEmptyElim (x.1 t))⟩
      obtain ⟨Lam, hLam⟩ : ∃ Lam : ℝ → (ℝ → ℝ) → Prop, ∀ ε l, Lam ε l ↔ (∀ s t, s ≤ t → Real.exp (-ε) * (t - s) ≤ l t - l s ∧ l t - l s ≤ Real.exp ε * (t - s)) ∧ ∀ t, |l t - t| ≤ ε := ⟨_, fun _ _ => Iff.rfl⟩
      obtain ⟨K, hK⟩ : ∃ K : ℝ → Set ℝ, ∀ ε t, t ∈ K ε ↔ t ∈ T ∧ |t| ≤ 1/ε ∧ ∀ o, o ∈ closure T → o ∉ T → 2*ε ≤ |t-o| := ⟨fun ε => {t | t ∈ T ∧ |t| ≤ 1/ε ∧ ∀ o, o ∈ closure T → o ∉ T → 2*ε ≤ |t-o|}, fun _ _ => Iff.rfl⟩
      obtain ⟨Rel, hRel⟩ : ∃ Rel : ℝ → (ℝ → S) → (ℝ → S) → Prop, ∀ ε f g, Rel ε f g ↔ ∃ l, Lam ε l ∧ (∀ e, IsEndpoint T e → l e = e) ∧ ∀ t ∈ K ε, dist (f t) (g (l t)) ≤ ε := ⟨_, fun _ _ _ => Iff.rfl⟩
      have Lsm : ∀ ε l, Lam ε l → StrictMono l := by
        as_aux_lemma =>
        intro ε l h s t hst
        have h1 := (((hLam ε l).1 h).1 s t hst.le).1
        have h2 : 0 < Real.exp (-ε) * (t - s) := mul_pos (Real.exp_pos _) (by linarith)
        linarith
      have Lcont : ∀ ε l, Lam ε l → Continuous l := by
        as_aux_lemma =>
        intro ε l h
        have hL : LipschitzWith (Real.exp ε).toNNReal l := by
          refine LipschitzWith.of_dist_le_mul fun s t => ?_
          rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.dist_eq, Real.dist_eq]
          rcases le_total s t with hst | hst
          · have h1 := ((hLam ε l).1 h).1 s t hst
            have h2 : 0 ≤ Real.exp (-ε) * (t - s) := mul_nonneg (Real.exp_pos _).le (by linarith)
            rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm s t, abs_of_nonneg (by linarith)]
            exact h1.2
          · have h1 := ((hLam ε l).1 h).1 t s hst
            have h2 : 0 ≤ Real.exp (-ε) * (s - t) := mul_nonneg (Real.exp_pos _).le (by linarith)
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            exact h1.2
        exact hL.continuous
      have Linv : ∀ ε l, Lam ε l → ∃ m, Lam ε m ∧ (∀ t, l (m t) = t) ∧ ∀ t, m (l t) = t := by
        as_aux_lemma =>
        intro ε l h
        have hb := ((hLam ε l).1 h).2
        have hsurj : Function.Surjective l := by
          refine (Lcont ε l h).surjective ?_ ?_
          · refine tendsto_atTop_mono (f := fun t => t - ε) (fun t => ?_) (tendsto_atTop_add_const_right _ _ tendsto_id)
            have := abs_le.1 (hb t); linarith
          · refine tendsto_atBot_mono (fun t => (?_ : l t ≤ t + ε)) (tendsto_atBot_add_const_right _ _ tendsto_id)
            have := abs_le.1 (hb t); linarith
        obtain ⟨m, hm⟩ := hsurj.hasRightInverse
        have hm2 : ∀ t, m (l t) = t := fun t => (Lsm ε l h).injective (hm _)
        refine ⟨m, (hLam _ _).2 ⟨?_, ?_⟩, hm, hm2⟩
        · intro s t hst
          have hms : m s ≤ m t := (Lsm ε l h).le_iff_le.1 (by rw [hm, hm]; exact hst)
          have h1 := ((hLam ε l).1 h).1 _ _ hms
          rw [hm, hm] at h1
          have e : Real.exp ε * Real.exp (-ε) = 1 := by rw [← Real.exp_add]; simp
          have p1 := Real.exp_pos ε
          have p2 := Real.exp_pos (-ε)
          constructor
          · calc Real.exp (-ε) * (t - s) ≤ Real.exp (-ε) * (Real.exp ε * (m t - m s)) := by gcongr; exact h1.2
              _ = (Real.exp ε * Real.exp (-ε)) * (m t - m s) := by ring
              _ = _ := by rw [e, one_mul]
          · calc m t - m s = (Real.exp ε * Real.exp (-ε)) * (m t - m s) := by rw [e, one_mul]
              _ = Real.exp ε * (Real.exp (-ε) * (m t - m s)) := by ring
              _ ≤ _ := by gcongr; exact h1.1
        · intro t
          have := hb (m t)
          rw [hm] at this
          rwa [abs_sub_comm]
      have Lcomp : ∀ ε δ l m, Lam ε l → Lam δ m → Lam (ε + δ) (fun t => m (l t)) := by
        as_aux_lemma =>
        intro ε δ l m hl hm
        refine (hLam _ _).2 ⟨?_, ?_⟩
        · intro s t hst
          have h1 := ((hLam ε l).1 hl).1 _ _ hst
          have h2 := ((hLam δ m).1 hm).1 _ _ ((Lsm ε l hl).monotone hst)
          have p1 := Real.exp_pos δ
          have p2 := Real.exp_pos (-δ)
          rw [neg_add, Real.exp_add, Real.exp_add]
          constructor
          · calc _ = Real.exp (-δ) * (Real.exp (-ε) * (t - s)) := by ring
              _ ≤ Real.exp (-δ) * (l t - l s) := by gcongr; exact h1.1
              _ ≤ _ := h2.1
          · calc _ ≤ Real.exp δ * (l t - l s) := h2.2
              _ ≤ Real.exp δ * (Real.exp ε * (t - s)) := by gcongr; exact h1.2
              _ = _ := by ring
        · intro t
          have h1 := abs_le.1 (((hLam ε l).1 hl).2 t)
          have h2 := abs_le.1 (((hLam δ m).1 hm).2 (l t))
          exact abs_le.2 ⟨by linarith, by linarith⟩
      have Lmono : ∀ ε δ l, ε ≤ δ → Lam ε l → Lam δ l := by
        as_aux_lemma =>
        intro ε δ l h hl
        refine (hLam _ _).2 ⟨?_, fun t => (((hLam ε l).1 hl).2 t).trans h⟩
        intro s t hst
        have h1 := ((hLam ε l).1 hl).1 _ _ hst
        have h0 : 0 ≤ t - s := by linarith
        constructor
        · refine le_trans ?_ h1.1
          gcongr
        · refine h1.2.trans ?_
          gcongr
      have Lid : ∀ ε, 0 ≤ ε → Lam ε (fun t => t) := by
        as_aux_lemma =>
        intro ε h
        refine (hLam _ _).2 ⟨?_, fun t => by simpa using h⟩
        intro s t hst
        have h0 : 0 ≤ t - s := by linarith
        constructor
        · have : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith
        · have : 1 ≤ Real.exp ε := Real.one_le_exp h
          nlinarith
      have Llim : ∀ ε (l : ℕ → ℝ → ℝ) m, (∀ k, Lam ε (l k)) → (∀ t, Tendsto (fun k => l k t) atTop (𝓝 (m t))) → Lam ε m := by
        as_aux_lemma =>
        intro ε l m h ht
        refine (hLam _ _).2 ⟨?_, ?_⟩
        · intro s t hst
          constructor
          · exact ge_of_tendsto' ((ht t).sub (ht s)) (fun k => (((hLam _ _).1 (h k)).1 s t hst).1)
          · exact le_of_tendsto' ((ht t).sub (ht s)) (fun k => (((hLam _ _).1 (h k)).1 s t hst).2)
        · intro t
          exact le_of_tendsto' ((ht t).sub_const t).abs (fun k => ((hLam _ _).1 (h k)).2 t)
      have Linterp : ∀ (t t' : ℕ → ℝ) (k : ℕ) (ρ g δ : ℝ), 0 < ρ → 0 < g → (∀ i < k, t i + g ≤ t (i+1)) →
          (∀ i ≤ k, |t i - t' i| ≤ δ) → 2*δ ≤ g*(1-Real.exp (-ρ)) → 2*k*δ ≤ ρ → t 0 = t' 0 → t k = t' k →
          ∃ l, Lam ρ l ∧ (∀ i ≤ k, l (t i) = t' i) ∧ (∀ s ≤ t 0, l s = s) ∧ (∀ s ≥ t k, l s = s) := by
        as_aux_lemma =>
        intro t t' k ρ g δ hρ hg hgap hclose hδ1 hδ2 h0 hk
        have hmono : ∀ i j, i ≤ j → j ≤ k → t i ≤ t j := by
          intro i j hij
          induction j, hij using Nat.le_induction with
          | base => intro _; exact le_rfl
          | succ n hn ih => intro h; have := hgap n (by omega); have := ih (by omega); linarith
        obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ i, w i = (t' (i+1) - t' i) / (t (i+1) - t i) - 1 := ⟨_, fun _ => rfl⟩
        obtain ⟨cl, hcl⟩ : ∃ cl : ℕ → ℝ → ℝ, ∀ i s, cl i s = max (t i) (min s (t (i+1))) - t i := ⟨_, fun _ _ => rfl⟩
        have hwm : ∀ i < k, w i * (t (i+1) - t i) = (t' (i+1) - t' i) - (t (i+1) - t i) := by
          intro i hi
          have := hgap i hi
          have : t (i+1) - t i ≠ 0 := by linarith
          simp only [hw]; field_simp
        have hwmabs : ∀ i < k, |w i * (t (i+1) - t i)| ≤ 2 * δ := by
          intro i hi
          rw [hwm i hi]
          have a1 := abs_le.1 (hclose i (by omega))
          have a2 := abs_le.1 (hclose (i+1) (by omega))
          exact abs_le.2 ⟨by linarith, by linarith⟩
        have hexp : 2 - Real.exp (-ρ) ≤ Real.exp ρ := by
          have e : Real.exp ρ * Real.exp (-ρ) = 1 := by rw [← Real.exp_add]; simp
          have h1 : 0 ≤ (Real.exp ρ - 1)^2 * Real.exp (-ρ) := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
          have h2 : (Real.exp ρ - 1)^2 * Real.exp (-ρ) = Real.exp ρ * (Real.exp ρ * Real.exp (-ρ)) - 2 * (Real.exp ρ * Real.exp (-ρ)) + Real.exp (-ρ) := by ring
          rw [h2, e] at h1
          linarith only [h1]
        have hexp1 : Real.exp (-ρ) < 1 := by rw [Real.exp_lt_one_iff]; linarith
        have hwb : ∀ i < k, Real.exp (-ρ) - 1 ≤ w i ∧ w i ≤ Real.exp ρ - 1 := by
          intro i hi
          have h1 := abs_le.1 (hwmabs i hi)
          have h2 := hgap i hi
          have h3 : 0 < t (i+1) - t i := by linarith
          have h4 : g * (1 - Real.exp (-ρ)) ≤ (t (i+1) - t i) * (1 - Real.exp (-ρ)) := by
            apply mul_le_mul_of_nonneg_right <;> linarith
          have h5 : (t (i+1) - t i) * (1 - Real.exp (-ρ)) ≤ (t (i+1) - t i) * (Real.exp ρ - 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hexp]) h3.le
          constructor
          · refine le_of_mul_le_mul_right ?_ h3
            have h6 : (Real.exp (-ρ) - 1) * (t (i+1) - t i) = -((t (i+1) - t i) * (1 - Real.exp (-ρ))) := by ring
            rw [h6]; linarith only [h1.1, h4, hδ1]
          · refine le_of_mul_le_mul_right ?_ h3
            rw [mul_comm (Real.exp ρ - 1)]
            linarith only [h1.2, h4, h5, hδ1]
        have hcl0 : ∀ i s, 0 ≤ cl i s := fun i s => by simp [hcl]
        have hclm : ∀ i s u, s ≤ u → cl i s ≤ cl i u := by
          intro i s u hsu
          simp only [hcl]
          gcongr
        have hcl1 : ∀ i < k, ∀ s, cl i s ≤ t (i+1) - t i := by
          intro i hi s
          have := hgap i hi
          simp only [hcl]
          have : max (t i) (min s (t (i+1))) ≤ t (i+1) := max_le (by linarith) (min_le_right _ _)
          linarith
        have hsum : ∀ s, ∀ j ≤ k, ∑ i ∈ Finset.range j, cl i s = max (t 0) (min s (t j)) - t 0 := by
          intro s j
          induction j with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            rw [Finset.sum_range_succ, ih (by omega)]
            have a1 := hmono 0 n (by omega) (by omega)
            have a2 := hgap n (by omega)
            simp only [hcl]
            rcases le_total s (t n) with hs | hs
            · rw [min_eq_left hs, min_eq_left (b := t (n+1)) (by linarith only [hs, a2, hg]), max_eq_left hs]; ring
            · rw [min_eq_right hs, max_eq_right a1]
              have m1 : t n ≤ min s (t (n+1)) := le_min hs (by linarith only [a2, hg])
              rw [max_eq_right m1, max_eq_right (a1.trans m1)]; ring
        have hge : ∀ s, ∀ m ≤ k, t m ≤ s → ∑ i ∈ Finset.range m, w i * cl i s = t' m - t m := by
          intro s m
          induction m with
          | zero => intro _ _; simp [h0]
          | succ n ih =>
            intro hn hs
            have a2 := hgap n (by omega)
            rw [Finset.sum_range_succ, ih (by omega) (by linarith)]
            have : cl n s = t (n+1) - t n := by
              simp only [hcl]
              rw [min_eq_right hs, max_eq_right (by linarith)]
            rw [this, hwm n (by omega)]
            ring
        have hle : ∀ i s, s ≤ t i → cl i s = 0 := by
          intro i s hs
          simp only [hcl]
          rw [max_eq_left ((min_le_left _ _).trans hs), sub_self]
        refine ⟨fun s => s + ∑ i ∈ Finset.range k, w i * cl i s, (hLam _ _).2 ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · intro s u hsu
          have hd : (u + ∑ i ∈ Finset.range k, w i * cl i u) - (s + ∑ i ∈ Finset.range k, w i * cl i s) = (u - s) + ∑ i ∈ Finset.range k, w i * (cl i u - cl i s) := by
            simp only [mul_sub, Finset.sum_sub_distrib]; ring
          have hS : ∑ i ∈ Finset.range k, (cl i u - cl i s) ≤ u - s := by
            rw [Finset.sum_sub_distrib, hsum u k le_rfl, hsum s k le_rfl]
            have m1 : min u (t k) ≤ min s (t k) + (u - s) := by
              rcases le_total s (t k) with h | h
              · rw [min_eq_left h]; linarith only [min_le_left u (t k)]
              · rw [min_eq_right h]; linarith only [min_le_right u (t k), hsu]
            have m2 : max (t 0) (min u (t k)) ≤ max (t 0) (min s (t k)) + (u - s) :=
              max_le (by linarith only [le_max_left (t 0) (min s (t k)), hsu]) (by linarith only [le_max_right (t 0) (min s (t k)), m1])
            linarith only [m2]
          have hS0 : 0 ≤ ∑ i ∈ Finset.range k, (cl i u - cl i s) :=
            Finset.sum_nonneg fun i _ => by linarith [hclm i s u hsu]
          have hu : ∑ i ∈ Finset.range k, w i * (cl i u - cl i s) ≤ (Real.exp ρ - 1) * ∑ i ∈ Finset.range k, (cl i u - cl i s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_right (hwb i (Finset.mem_range.1 hi)).2 (by linarith [hclm i s u hsu])
          have hl : (Real.exp (-ρ) - 1) * ∑ i ∈ Finset.range k, (cl i u - cl i s) ≤ ∑ i ∈ Finset.range k, w i * (cl i u - cl i s) := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun i hi => ?_
            exact mul_le_mul_of_nonneg_right (hwb i (Finset.mem_range.1 hi)).1 (by linarith [hclm i s u hsu])
          have hexp2 : 1 < Real.exp ρ := by linarith
          simp only [hd]
          constructor
          · have q := mul_le_mul_of_nonpos_left hS (show Real.exp (-ρ) - 1 ≤ 0 by linarith only [hexp1])
            have q2 : Real.exp (-ρ) * (u - s) = (Real.exp (-ρ) - 1) * (u - s) + (u - s) := by ring
            rw [q2]; linarith only [q, hl]
          · have q := mul_le_mul_of_nonneg_left hS (show 0 ≤ Real.exp ρ - 1 by linarith only [hexp2])
            have q2 : Real.exp ρ * (u - s) = (Real.exp ρ - 1) * (u - s) + (u - s) := by ring
            rw [q2]; linarith only [q, hu]
        · intro s
          have : s + ∑ i ∈ Finset.range k, w i * cl i s - s = ∑ i ∈ Finset.range k, w i * cl i s := by ring
          rw [this]
          calc |∑ i ∈ Finset.range k, w i * cl i s| ≤ ∑ i ∈ Finset.range k, |w i * cl i s| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i ∈ Finset.range k, 2 * δ := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi' := Finset.mem_range.1 hi
              refine le_trans ?_ (hwmabs i hi')
              rw [abs_mul, abs_mul, abs_of_nonneg (hcl0 i s), abs_of_nonneg (a := t (i+1) - t i) (by linarith [hgap i hi'])]
              exact mul_le_mul_of_nonneg_left (hcl1 i hi' s) (abs_nonneg _)
            _ ≤ ρ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linarith
        · intro j hj
          have : ∀ m, j ≤ m → m ≤ k → ∑ i ∈ Finset.range m, w i * cl i (t j) = t' j - t j := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => intro _; exact hge _ _ hj le_rfl
            | succ n hn ih =>
              intro hn'
              rw [Finset.sum_range_succ, ih (by omega), hle n (t j) (hmono j n hn (by omega))]
              ring
          simp only [this k hj le_rfl]
          ring
        · intro s hs
          have : ∑ i ∈ Finset.range k, w i * cl i s = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            rw [hle i s (hs.trans (hmono 0 i (by omega) (Finset.mem_range.1 hi).le)), mul_zero]
          simp only [this, add_zero]
        · intro s hs
          simp only [hge s k le_rfl hs, hk]
          ring
      have find : ∀ (t : ℕ → ℝ) (k : ℕ) (s : ℝ), t 0 ≤ s → s < t k → ∃ i < k, t i ≤ s ∧ s < t (i+1) := by
        as_aux_lemma =>
        intro t k s h0 hk
        induction k with
        | zero => linarith
        | succ n ih =>
          by_cases h : s < t n
          · obtain ⟨i, hi, h1⟩ := ih h
            exact ⟨i, by omega, h1⟩
          · exact ⟨n, by omega, not_lt.1 h, hk⟩
      have part : ∀ (f : ℝ → S) (a b ε : ℝ), IsCadlagOn T f → a ≤ b → Icc a b ⊆ T → 0 < ε →
          ∃ (k : ℕ) (t : ℕ → ℝ), t 0 = a ∧ t k = b ∧ (∀ i < k, t i < t (i+1)) ∧
            ∀ i < k, ∀ s, t i ≤ s → s < t (i+1) → dist (f (t i)) (f s) ≤ ε := by
        as_aux_lemma =>
        intro f a b ε hf hab hT hε
        set R : ℝ → ℝ → Prop := fun s u => s < u ∧ ∀ v, s ≤ v → v < u → dist (f s) (f v) ≤ ε with hR
        have key : Relation.ReflTransGen R a b := by
          set A : Set ℝ := {u | u ∈ Icc a b ∧ Relation.ReflTransGen R a u} with hA
          have haA : a ∈ A := ⟨⟨le_rfl, hab⟩, Relation.ReflTransGen.refl⟩
          have hbd : BddAbove A := ⟨b, fun u hu => hu.1.2⟩
          set c := sSup A with hc
          have hac : a ≤ c := le_csSup hbd haA
          have hcb : c ≤ b := csSup_le ⟨a, haA⟩ fun u hu => hu.1.2
          have hcT : c ∈ T := hT ⟨hac, hcb⟩
          have hcA : c ∈ A := by
            refine ⟨⟨hac, hcb⟩, ?_⟩
            obtain ⟨l, hl⟩ := (hf c hcT).2
            have h1 := (Metric.tendsto_nhdsWithin_nhds.1 hl) (ε/2) (by linarith)
            obtain ⟨η, hη, h1⟩ := h1
            obtain ⟨u, huA, hu⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ (show c - η < sSup A by linarith)
            rcases (le_csSup hbd huA).eq_or_lt with h | h
            · rw [← hc] at h; rw [← h]; exact huA.2
            · rw [← hc] at h
              refine huA.2.tail ⟨h, fun v hv1 hv2 => ?_⟩
              have e1 : ∀ v, u ≤ v → v < c → dist (f v) l < ε/2 := by
                intro v hv1 hv2
                refine h1 ⟨hT ⟨huA.1.1.trans hv1, hv2.le.trans hcb⟩, hv2⟩ ?_
                rw [Real.dist_eq, abs_lt]; constructor <;> linarith
              have := dist_triangle_right (f u) (f v) l
              linarith [e1 u le_rfl h, e1 v hv1 hv2]
          rcases hcb.eq_or_lt with h | h
          · rw [← h]; exact hcA.2
          · exfalso
            obtain ⟨η, hη, h1⟩ := Metric.continuousWithinAt_iff.1 (hf c hcT).1 ε hε
            have hd : min b (c + η) ∈ A := by
              have hlt : c < min b (c + η) := lt_min h (by linarith)
              refine ⟨⟨hac.trans hlt.le, min_le_left _ _⟩, hcA.2.tail ⟨hlt, fun v hv1 hv2 => ?_⟩⟩
              rw [dist_comm]
              refine (h1 ⟨hT ⟨hac.trans hv1, (hv2.trans_le (min_le_left _ _)).le⟩, hv1⟩ ?_).le
              have := hv2.trans_le (min_le_right _ _)
              rw [Real.dist_eq, abs_lt]; constructor <;> linarith
            have := le_csSup hbd hd
            have hlt : c < min b (c + η) := lt_min h (by linarith)
            linarith
        clear hab hT
        induction key with
        | refl => exact ⟨0, fun _ => a, rfl, rfl, by simp, by simp⟩
        | @tail c d _ hcd ih =>
          obtain ⟨k, t, h0, hk, hlt, hosc⟩ := ih
          refine ⟨k+1, fun i => if i ≤ k then t i else d, by simp [h0], by simp, ?_, ?_⟩
          · intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
            · simp [h.le, Nat.succ_le_of_lt h, hlt i h]
            · subst h; simp [hk, hcd.1]
          · intro i hi s
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
            · simp only [h.le, Nat.succ_le_of_lt h, if_true]; exact hosc i h s
            · subst h; simp only [le_refl, if_true, hk]
              simp only [show ¬ (i + 1 ≤ i) by omega, if_false]
              exact hcd.2 s
      have cpt : ∀ (f : ℝ → S) (c d : ℝ), IsCadlagOn T f → c < d → Icc c d ⊆ T → ∃ p, c < p ∧ p < d ∧ ContinuousWithinAt f T p := by
        as_aux_lemma =>
        intro f c d hf hcd hT
        have h := fun n : ℕ => part f c d (1/((n:ℝ)+1)) hf hcd.le hT (by positivity)
        choose k t h0 hk hlt hosc using h
        have hC : (range (fun p : ℕ × ℕ => t p.1 p.2)).Countable := countable_range _
        obtain ⟨p, hp, hpc, hpd⟩ := (hC.dense_compl ℝ).exists_between hcd
        refine ⟨p, hpc, hpd, ?_⟩
        apply ContinuousAt.continuousWithinAt
        rw [Metric.continuousAt_iff']
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε/2 by linarith)
        obtain ⟨i, hi, h1, h2⟩ := find (t n) (k n) p (by rw [h0]; exact hpc.le) (by rw [hk]; exact hpd)
        have h1' : t n i < p := lt_of_le_of_ne h1 fun h => hp ⟨(n, i), h⟩
        filter_upwards [Ioo_mem_nhds h1' h2] with v hv
        have := dist_triangle_left (f v) (f p) (f (t n i))
        linarith [hosc n i hi v hv.1.le hv.2, hosc n i hi p h1 h2]
      have Kanti : ∀ ε ε', 0 < ε' → ε' ≤ ε → K ε ⊆ K ε' := by
        as_aux_lemma =>
        intro ε ε' h0 h t ht
        obtain ⟨h1, h2, h3⟩ := (hK _ _).1 ht
        refine (hK _ _).2 ⟨h1, h2.trans ?_, fun o ho1 ho2 => le_trans (by linarith) (h3 o ho1 ho2)⟩
        exact one_div_le_one_div_of_le h0 h
      have Kmove : ∀ ε ε' l, 0 < ε → ε ≤ 1 → ε' ≤ ε/2 → Lam ε' l → (∀ e, IsEndpoint T e → l e = e) → ∀ t ∈ K ε, l t ∈ K (ε/2) := by
        as_aux_lemma =>
        intro ε ε' l h0 h1 hε hl hfix t ht
        obtain ⟨t1, t2, t3⟩ := (hK _ _).1 ht
        have hmv := abs_le.1 (((hLam _ _).1 hl).2 t)
        have hmT : l t ∈ T := by
          by_contra hn
          rcases le_total t (l t) with hle | hle
          · have hub : ∀ u ∈ T, u ≤ l t := by
              intro u hu
              by_contra hc
              exact hn (hT.out t1 hu ⟨hle, (not_le.1 hc).le⟩)
            have hc1 : sSup T ∈ closure T := csSup_mem_closure ⟨t, t1⟩ ⟨_, hub⟩
            have hc2 : t ≤ sSup T := le_csSup ⟨_, hub⟩ t1
            have hc3 : sSup T ≤ l t := csSup_le ⟨t, t1⟩ hub
            by_cases hcT : sSup T ∈ T
            · have := hfix _ (Or.inr ⟨hcT, fun u hu => le_csSup ⟨_, hub⟩ hu⟩)
              have h5 := (Lsm _ _ hl).monotone hc2
              rw [this] at h5
              exact hn (by rw [le_antisymm h5 hc3]; exact hcT)
            · have := t3 _ hc1 hcT
              rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
              linarith
          · have hub : ∀ u ∈ T, l t ≤ u := by
              intro u hu
              by_contra hc
              exact hn (hT.out hu t1 ⟨(not_le.1 hc).le, hle⟩)
            have hc1 : sInf T ∈ closure T := csInf_mem_closure ⟨t, t1⟩ ⟨_, hub⟩
            have hc2 : sInf T ≤ t := csInf_le ⟨_, hub⟩ t1
            have hc3 : l t ≤ sInf T := le_csInf ⟨t, t1⟩ hub
            by_cases hcT : sInf T ∈ T
            · have := hfix _ (Or.inl ⟨hcT, fun u hu => csInf_le ⟨_, hub⟩ hu⟩)
              have h5 := (Lsm _ _ hl).monotone hc2
              rw [this] at h5
              exact hn (by rw [le_antisymm hc3 h5]; exact hcT)
            · have := t3 _ hc1 hcT
              rw [abs_of_nonneg (by linarith)] at this
              linarith
        refine (hK _ _).2 ⟨hmT, ?_, ?_⟩
        · have e1 : 1/(ε/2) = 1/ε + 1/ε := by field_simp; norm_num
          have e2 : 1 ≤ 1/ε := by rw [le_div_iff₀ h0]; linarith
          have := abs_le.1 t2
          rw [e1]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · intro o ho1 ho2
          have := t3 o ho1 ho2
          have h6 := abs_sub_abs_le_abs_sub (t - o) (l t - o)
          have h7 : |t - o - (l t - o)| ≤ ε/2 := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
      have Kex : ∀ t ∈ T, ∃ ε0, 0 < ε0 ∧ ε0 ≤ 1 ∧ ∃ η, 0 < η ∧ ∀ s ∈ T, |s - t| < η → s ∈ K ε0 := by
        as_aux_lemma =>
        intro t ht
        have hup : ∃ d, 0 < d ∧ ∀ o, o ∈ closure T → o ∉ T → t ≤ o → d ≤ o - t := by
          by_cases h : ∃ u ∈ T, t < u
          · obtain ⟨u, hu, htu⟩ := h
            refine ⟨u - t, by linarith, fun o _ ho hto => ?_⟩
            by_contra hc
            exact ho (hT.out ht hu ⟨hto, by linarith⟩)
          · push Not at h
            refine ⟨1, one_pos, fun o ho1 ho2 hto => ?_⟩
            have : o ≤ t := (closure_minimal h isClosed_Iic) ho1
            exact absurd (by rw [le_antisymm this hto]; exact ht) ho2
        have hdn : ∃ d, 0 < d ∧ ∀ o, o ∈ closure T → o ∉ T → o ≤ t → d ≤ t - o := by
          by_cases h : ∃ u ∈ T, u < t
          · obtain ⟨u, hu, htu⟩ := h
            refine ⟨t - u, by linarith, fun o _ ho hto => ?_⟩
            by_contra hc
            exact ho (hT.out hu ht ⟨by linarith, hto⟩)
          · push Not at h
            refine ⟨1, one_pos, fun o ho1 ho2 hto => ?_⟩
            have : t ≤ o := (closure_minimal h isClosed_Ici) ho1
            exact absurd (by rw [le_antisymm hto this]; exact ht) ho2
        obtain ⟨d1, hd1, h1⟩ := hup
        obtain ⟨d2, hd2, h2⟩ := hdn
        have hA : 0 < |t| + 1 := by positivity
        obtain ⟨d, hd, hdd1, hdd2⟩ : ∃ d, 0 < d ∧ d ≤ d1 ∧ d ≤ d2 := ⟨min d1 d2, lt_min hd1 hd2, min_le_left _ _, min_le_right _ _⟩
        obtain ⟨ε0, e0, e1, e2⟩ : ∃ ε0, 0 < ε0 ∧ ε0 ≤ d/4 ∧ ε0 ≤ 1/(|t|+1) := ⟨min (d/4) (1/(|t|+1)), lt_min (by linarith) (by positivity), min_le_left _ _, min_le_right _ _⟩
        have e3 : |t| + 1 ≤ 1/ε0 := by
          rw [le_div_iff₀ e0]; rw [le_div_iff₀ hA] at e2; linarith
        refine ⟨ε0, e0, e2.trans ?_, min 1 (d/2), lt_min one_pos (by linarith), fun s hs hst => (hK _ _).2 ⟨hs, ?_, ?_⟩⟩
        · rw [div_le_iff₀ hA]; linarith [abs_nonneg t]
        · have := hst.trans_le (min_le_left _ _)
          have := abs_sub_abs_le_abs_sub s t
          linarith
        · intro o ho1 ho2
          have h5 := abs_lt.1 (hst.trans_le (min_le_right _ _))
          rcases le_total t o with h | h
          · have := h1 o ho1 ho2 h
            rw [abs_sub_comm]
            refine le_trans ?_ (le_abs_self _)
            linarith
          · have := h2 o ho1 ho2 h
            refine le_trans ?_ (le_abs_self _)
            linarith
      have Kicc : ∀ a b, a ≤ b → Icc a b ⊆ T → ∃ ε0, 0 < ε0 ∧ ε0 ≤ 1 ∧ Icc a b ⊆ K ε0 := by
        as_aux_lemma =>
        intro a b hab hs
        have haT := hs ⟨le_rfl, hab⟩
        have hbT := hs ⟨hab, le_rfl⟩
        obtain ⟨e1, p1, q1, η1, r1, s1⟩ := Kex a haT
        obtain ⟨e2, p2, q2, η2, r2, s2⟩ := Kex b hbT
        have h1 := (hK _ _).1 (Kanti e1 (min e1 e2) (lt_min p1 p2) (min_le_left _ _) (s1 a haT (by simpa using r1)))
        have h2 := (hK _ _).1 (Kanti e2 (min e1 e2) (lt_min p1 p2) (min_le_right _ _) (s2 b hbT (by simpa using r2)))
        refine ⟨min e1 e2, lt_min p1 p2, (min_le_left _ _).trans q1, fun s hs' => (hK _ _).2 ⟨hs hs', ?_, ?_⟩⟩
        · have a1 := abs_le.1 h1.2.1
          have a2 := abs_le.1 h2.2.1
          exact abs_le.2 ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        · intro o ho1 ho2
          by_cases hoa : o < a
          · have := h1.2.2 o ho1 ho2
            rw [abs_of_pos (by linarith)] at this
            refine le_trans ?_ (le_abs_self _)
            linarith [hs'.1]
          · have hob : b < o := by
              by_contra hc
              exact ho2 (hs ⟨not_lt.1 hoa, not_lt.1 hc⟩)
            have := h2.2.2 o ho1 ho2
            rw [abs_sub_comm, abs_of_pos (by linarith)] at this
            rw [abs_sub_comm]
            refine le_trans ?_ (le_abs_self _)
            linarith [hs'.2]
      have Kcov : ∀ ε, 0 < ε → (K ε).Nonempty → ∃ a b, a ≤ b ∧ Icc a b ⊆ T ∧ K ε ⊆ Icc a b ∧ (IsLeast T a ∨ ∃ u ∈ T, u < a) ∧ (IsGreatest T b ∨ ∃ u ∈ T, b < u) := by
        as_aux_lemma =>
        intro ε hε hne
        obtain ⟨t0, ht0⟩ := hne
        have hKT : K ε ⊆ T := fun t ht => ((hK _ _).1 ht).1
        have hup : ∃ b ∈ T, (∀ t ∈ K ε, t ≤ b) ∧ (IsGreatest T b ∨ ∃ u ∈ T, b < u) := by
          by_cases hg : ∃ g, IsGreatest T g
          · obtain ⟨g, hg⟩ := hg
            exact ⟨g, hg.1, fun t ht => hg.2 (hKT ht), Or.inl hg⟩
          · have hng : ∀ b ∈ T, ∃ u ∈ T, b < u := by
              intro b hb
              by_contra hc
              push Not at hc
              exact hg ⟨b, hb, hc⟩
            have : ∃ b ∈ T, (∀ t ∈ K ε, t ≤ b) := by
              by_contra hc
              push Not at hc
              have hbd : BddAbove T := ⟨1/ε, fun b hb => by
                obtain ⟨t, ht, hbt⟩ := hc b hb
                have := abs_le.1 ((hK _ _).1 ht).2.1
                linarith⟩
              have hcl := csSup_mem_closure ⟨t0, hKT ht0⟩ hbd
              have hnT : sSup T ∉ T := fun h => hg ⟨_, h, fun u hu => le_csSup hbd hu⟩
              obtain ⟨b, hb, hbc⟩ := exists_lt_of_lt_csSup ⟨t0, hKT ht0⟩ (show sSup T - 2*ε < sSup T by linarith)
              obtain ⟨t, ht, hbt⟩ := hc b hb
              have h5 := ((hK _ _).1 ht).2.2 _ hcl hnT
              have h6 := le_csSup hbd (hKT ht)
              rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h5
              linarith
            obtain ⟨b, hb, hb2⟩ := this
            exact ⟨b, hb, hb2, Or.inr (hng b hb)⟩
        have hdn : ∃ b ∈ T, (∀ t ∈ K ε, b ≤ t) ∧ (IsLeast T b ∨ ∃ u ∈ T, u < b) := by
          by_cases hg : ∃ g, IsLeast T g
          · obtain ⟨g, hg⟩ := hg
            exact ⟨g, hg.1, fun t ht => hg.2 (hKT ht), Or.inl hg⟩
          · have hng : ∀ b ∈ T, ∃ u ∈ T, u < b := by
              intro b hb
              by_contra hc
              push Not at hc
              exact hg ⟨b, hb, hc⟩
            have : ∃ b ∈ T, (∀ t ∈ K ε, b ≤ t) := by
              by_contra hc
              push Not at hc
              have hbd : BddBelow T := ⟨-(1/ε), fun b hb => by
                obtain ⟨t, ht, hbt⟩ := hc b hb
                have := abs_le.1 ((hK _ _).1 ht).2.1
                linarith⟩
              have hcl := csInf_mem_closure ⟨t0, hKT ht0⟩ hbd
              have hnT : sInf T ∉ T := fun h => hg ⟨_, h, fun u hu => csInf_le hbd hu⟩
              obtain ⟨b, hb, hbc⟩ := exists_lt_of_csInf_lt ⟨t0, hKT ht0⟩ (show sInf T < sInf T + 2*ε by linarith)
              obtain ⟨t, ht, hbt⟩ := hc b hb
              have h5 := ((hK _ _).1 ht).2.2 _ hcl hnT
              have h6 := csInf_le hbd (hKT ht)
              rw [abs_of_nonneg (by linarith)] at h5
              linarith
            obtain ⟨b, hb, hb2⟩ := this
            exact ⟨b, hb, hb2, Or.inr (hng b hb)⟩
        obtain ⟨a, ha, ha1, ha2⟩ := hdn
        obtain ⟨b, hb, hb1, hb2⟩ := hup
        exact ⟨a, b, (ha1 _ ht0).trans (hb1 _ ht0), hT.out ha hb, fun t ht => ⟨ha1 t ht, hb1 t ht⟩, ha2, hb2⟩
      have Kcov2 : ∀ (f : ℝ → S), IsCadlagOn T f → ∀ ε, 0 < ε → (K ε).Nonempty → ∃ a b, a ≤ b ∧ Icc a b ⊆ T ∧ K ε ⊆ Icc a b ∧ (ContinuousWithinAt f T a ∨ IsEndpoint T a) ∧ (ContinuousWithinAt f T b ∨ IsEndpoint T b) := by
        as_aux_lemma =>
        intro f hf ε hε hne
        obtain ⟨a, b, hab, hs, hKab, ha, hb⟩ := Kcov ε hε hne
        have haT := hs ⟨le_rfl, hab⟩
        have hbT := hs ⟨hab, le_rfl⟩
        have hA : ∃ a' ∈ T, a' ≤ a ∧ (ContinuousWithinAt f T a' ∨ IsEndpoint T a') := by
          rcases ha with ha | ⟨u, hu, hua⟩
          · exact ⟨a, haT, le_rfl, Or.inr (Or.inl ha)⟩
          · obtain ⟨p, p1, p2, p3⟩ := cpt f u a hf hua (hT.out hu haT)
            exact ⟨p, hT.out hu haT ⟨p1.le, p2.le⟩, p2.le, Or.inl p3⟩
        have hB : ∃ a' ∈ T, b ≤ a' ∧ (ContinuousWithinAt f T a' ∨ IsEndpoint T a') := by
          rcases hb with ha | ⟨u, hu, hua⟩
          · exact ⟨b, hbT, le_rfl, Or.inr (Or.inr ha)⟩
          · obtain ⟨p, p1, p2, p3⟩ := cpt f b u hf hua (hT.out hbT hu)
            exact ⟨p, hT.out hbT hu ⟨p1.le, p2.le⟩, p1.le, Or.inl p3⟩
        obtain ⟨a', ha', haa, ha2⟩ := hA
        obtain ⟨b', hb', hbb, hb2⟩ := hB
        exact ⟨a', b', by linarith, hT.out ha' hb', fun t ht => ⟨haa.trans (hKab ht).1, (hKab ht).2.trans hbb⟩, ha2, hb2⟩
      have Rmono : ∀ ε ε' f g, 0 < ε → ε ≤ ε' → Rel ε f g → Rel ε' f g := by
        as_aux_lemma =>
        intro ε ε' f g h0 h h1
        obtain ⟨l, hl, hf, hd⟩ := (hRel _ _ _).1 h1
        exact (hRel _ _ _).2 ⟨l, Lmono _ _ _ h hl, hf, fun t ht => (hd t (Kanti _ _ h0 h ht)).trans h⟩
      have Rrefl : ∀ ε f, 0 < ε → Rel ε f f := by
        as_aux_lemma =>
        intro ε f h0
        exact (hRel _ _ _).2 ⟨_, Lid ε h0.le, fun _ _ => rfl, fun t _ => by simpa using h0.le⟩
      have Rsymm : ∀ ε f g, 0 < ε → ε ≤ 1 → Rel (ε/2) f g → Rel ε g f := by
        as_aux_lemma =>
        intro ε f g h0 h1 h
        obtain ⟨l, hl, hf, hd⟩ := (hRel _ _ _).1 h
        obtain ⟨m, hm, h2, h3⟩ := Linv _ _ hl
        have hmf : ∀ e, IsEndpoint T e → m e = e := fun e he => by
          have := h3 e; rwa [hf e he] at this
        refine (hRel _ _ _).2 ⟨m, Lmono _ _ _ (by linarith) hm, hmf, fun t ht => ?_⟩
        have := hd (m t) (Kmove ε (ε/2) m h0 h1 le_rfl hm hmf t ht)
        rw [h2, dist_comm] at this
        linarith
      have Rcomp : ∀ ε f g h, 0 < ε → ε ≤ 1 → Rel (ε/2) f g → Rel (ε/2) g h → Rel ε f h := by
        as_aux_lemma =>
        intro ε f g h h0 h1 r1 r2
        obtain ⟨l, hl, hf, hd⟩ := (hRel _ _ _).1 r1
        obtain ⟨m, hm, hmf, hd2⟩ := (hRel _ _ _).1 r2
        refine (hRel _ _ _).2 ⟨fun t => m (l t), ?_, fun e he => by simp only [hf e he, hmf e he], fun t ht => ?_⟩
        · have := Lcomp _ _ _ _ hl hm
          rwa [add_halves] at this
        · have a1 := hd t (Kanti ε (ε/2) (by linarith) (by linarith) ht)
          have a2 := hd2 (l t) (Kmove ε (ε/2) l h0 h1 le_rfl hl hf t ht)
          have := dist_triangle (f t) (g (l t)) (h (m (l t)))
          linarith
      have J1a : ∀ (a b δ : ℝ) (x y : ℝ → S), 0 < δ → j1Dist a b x y < ENNReal.ofReal δ → ∃ l, IsTimeChange a b l ∧ ∀ t ∈ Icc a b, |l t - t| ≤ δ ∧ dist (x t) (y (l t)) ≤ δ := by
        as_aux_lemma =>
        intro a b δ x y hδ h
        unfold j1Dist at h
        simp only [iInf_lt_iff] at h
        obtain ⟨l, hl, h⟩ := h
        refine ⟨l, hl, fun t ht => ?_⟩
        have h1 := (max_lt_iff.1 h).1
        have h2 := (max_lt_iff.1 h).2
        unfold supDist at h1 h2
        have e1 := ((le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (l t) (id t)) t ht).trans_lt h1).le
        have e2 := ((le_iSup₂ (f := fun t (_ : t ∈ Icc a b) => edist (x t) ((y ∘ l) t)) t ht).trans_lt h2).le
        rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hδ.le] at e1 e2
        exact ⟨by simpa [Real.dist_eq] using e1, e2⟩
      have J1b : ∀ (a b δ : ℝ) (x y : ℝ → S) (l : ℝ → ℝ), 0 < δ → IsTimeChange a b l → (∀ t ∈ Icc a b, |l t - t| ≤ δ ∧ dist (x t) (y (l t)) ≤ δ) → j1Dist a b x y ≤ ENNReal.ofReal δ := by
        as_aux_lemma =>
        intro a b δ x y l hδ hl h
        unfold j1Dist
        refine (iInf₂_le l hl).trans (max_le ?_ ?_)
        · unfold supDist
          refine iSup₂_le fun t ht => ?_
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using (h t ht).1)
        · unfold supDist
          refine iSup₂_le fun t ht => ?_
          rw [edist_dist]
          exact ENNReal.ofReal_le_ofReal (h t ht).2
      have gap : ∀ (t : ℕ → ℝ) (k : ℕ), (∀ i < k, t i < t (i+1)) → ∃ g, 0 < g ∧ ∀ i < k, t i + g ≤ t (i+1) := by
        as_aux_lemma =>
        intro t k h
        induction k with
        | zero => exact ⟨1, one_pos, by simp⟩
        | succ n ih =>
          obtain ⟨g, hg, h1⟩ := ih fun i hi => h i (by omega)
          refine ⟨min g (t (n+1) - t n), lt_min hg (by linarith [h n (by omega)]), fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
          · linarith [h1 i hi, min_le_left g (t (n+1) - t n)]
          · subst hi; linarith [min_le_right g (t (i+1) - t i)]
      have pickδ : ∀ (g ε : ℝ) (k : ℕ), 0 < g → 0 < ε → ∃ δ, 0 < δ ∧ δ ≤ ε/2 ∧ 2*δ ≤ g*(1-Real.exp (-ε)) ∧ 2*k*δ ≤ ε := by
        as_aux_lemma =>
        intro g ε k hg hε
        have h1 : 0 < 1 - Real.exp (-ε) := by
          have : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
          linarith
        have h2 : 0 < g*(1-Real.exp (-ε))/2 := by positivity
        have h3 : 0 < ε/(2*(k+1)) := by positivity
        obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε/2 ∧ δ ≤ g*(1-Real.exp (-ε))/2 ∧ δ ≤ ε/(2*(k+1)) :=
          ⟨min (ε/2) (min (g*(1-Real.exp (-ε))/2) (ε/(2*(k+1)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
        refine ⟨δ, d0, d1, by linarith, ?_⟩
        rw [le_div_iff₀ (by positivity)] at d3
        nlinarith
      have tmono : ∀ (t : ℕ → ℝ) (k : ℕ), (∀ i < k, t i < t (i+1)) → ∀ i j, i ≤ j → j ≤ k → t i ≤ t j := by
        as_aux_lemma =>
        intro t k h i j hij
        induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ n hn ih => intro h'; have := h n (by omega); have := ih (by omega); linarith
      have fromJ1 : ∀ (fs : ℕ → ℝ → S) (f : ℝ → S), J1Tendsto T fs f → ∀ ε, 0 < ε → ∀ᶠ n in atTop, Rel ε f (fs n) := by
        as_aux_lemma =>
        intro fs f hJ ε hε
        obtain ⟨_, hf, hJ⟩ := hJ
        by_cases hne : (K ε).Nonempty
        swap
        · refine Eventually.of_forall fun n => (hRel _ _ _).2 ⟨_, Lid ε hε.le, fun _ _ => rfl, fun t ht => absurd ⟨t, ht⟩ hne⟩
        obtain ⟨a, b, hab, hs, hKab, ha, hb⟩ := Kcov2 f hf ε hε hne
        obtain ⟨k, t, t0, tk, tlt, hosc⟩ := part f a b (ε/4) hf hab hs (by linarith)
        obtain ⟨g, hg, hgap⟩ := gap t k tlt
        obtain ⟨δ, d0, d1, d2, d3⟩ := pickδ g ε k hg hε
        have hm := tmono t k tlt
        filter_upwards [(hJ a b hab hs ha hb).eventually (Iio_mem_nhds (show 0 < ENNReal.ofReal δ by simpa using d0))] with n hn
        obtain ⟨l, hl, hl2⟩ := J1a a b δ _ _ d0 hn
        have htI : ∀ i ≤ k, t i ∈ Icc a b := fun i hi => ⟨by rw [← t0]; exact hm 0 i (by omega) hi, by rw [← tk]; exact hm i k hi le_rfl⟩
        have : ∀ i, ∃ u, i ≤ k → u ∈ Icc a b ∧ l u = t i := by
          intro i
          by_cases hi : i ≤ k
          · have := htI i hi
            rw [← hl.2.2] at this
            obtain ⟨u, hu, hu2⟩ := this
            exact ⟨u, fun _ => ⟨hu, hu2⟩⟩
          · exact ⟨0, fun h => absurd h hi⟩
        choose t' ht' using this
        have hlm : ∀ u ∈ Icc a b, l u ∈ Icc a b := fun u hu => by rw [← hl.2.2]; exact ⟨u, hu, rfl⟩
        have la : l a = a := by
          obtain ⟨u, hu, hu2⟩ : a ∈ l '' Icc a b := by rw [hl.2.2]; exact ⟨le_rfl, hab⟩
          have := hl.1.monotoneOn ⟨le_rfl, hab⟩ hu hu.1
          have h2 := (hlm a ⟨le_rfl, hab⟩).1
          linarith
        have lb : l b = b := by
          obtain ⟨u, hu, hu2⟩ : b ∈ l '' Icc a b := by rw [hl.2.2]; exact ⟨hab, le_rfl⟩
          have := hl.1.monotoneOn hu ⟨hab, le_rfl⟩ hu.2
          have h2 := (hlm b ⟨hab, le_rfl⟩).2
          linarith
        have t'0 : t' 0 = a := hl.1.injOn (ht' 0 (by omega)).1 ⟨le_rfl, hab⟩ (by rw [(ht' 0 (by omega)).2, la, t0])
        have t'k : t' k = b := hl.1.injOn (ht' k le_rfl).1 ⟨hab, le_rfl⟩ (by rw [(ht' k le_rfl).2, lb, tk])
        obtain ⟨lam, L1, L2, L3, L4⟩ := Linterp t t' k ε g δ hε hg hgap (fun i hi => by
          have := (hl2 (t' i) (ht' i hi).1).1
          rwa [(ht' i hi).2] at this) d2 d3 (by rw [t0, t'0]) (by rw [tk, t'k])
        refine (hRel _ _ _).2 ⟨lam, L1, ?_, ?_⟩
        · rintro e (he | he)
          · exact L3 e (by rw [t0]; exact he.2 (hs ⟨le_rfl, hab⟩))
          · exact L4 e (by rw [tk]; exact he.2 (hs ⟨hab, le_rfl⟩))
        · intro s hsK
          have hsI := hKab hsK
          rcases hsI.2.eq_or_lt with h | h
          · have e1 : lam s = s := L4 s (by rw [tk, h])
            rw [e1]
            have := (hl2 s hsI).2
            rw [h, lb, dist_comm] at this
            rw [h]; linarith
          · obtain ⟨i, hi, i1, i2⟩ := find t k s (by rw [t0]; exact hsI.1) (by rw [tk]; exact h)
            have m1 := (Lsm _ _ L1).monotone i1
            have m2 := (Lsm _ _ L1) i2
            rw [L2 i hi.le] at m1
            rw [L2 (i+1) hi] at m2
            have q1 := ht' i hi.le
            have q2 := ht' (i+1) hi
            have hI : lam s ∈ Icc a b := ⟨q1.1.1.trans m1, m2.le.trans q2.1.2⟩
            have n1 := hl.1.monotoneOn q1.1 hI m1
            have n2 := hl.1 hI q2.1 m2
            rw [q1.2] at n1
            rw [q2.2] at n2
            have o1 := hosc i hi s i1 i2
            have o2 := hosc i hi _ n1 n2
            have o3 := (hl2 _ hI).2
            have r1 := dist_triangle_left (f s) (f (l (lam s))) (f (t i))
            have r2 := dist_triangle (f s) (f (l (lam s))) (fs n (lam s))
            rw [dist_comm] at o3
            rw [dist_comm] at r1
            have r3 : dist (f s) (f (l (lam s))) ≤ ε/4 + ε/4 := by rw [dist_comm]; linarith
            linarith
      have toJ1 : ∀ (fs : ℕ → ℝ → S) (f : ℝ → S), (∀ ε, 0 < ε → ε ≤ 1 → ∀ᶠ n in atTop, Rel ε (fs n) f) → ∀ a b : ℝ, a ≤ b → Icc a b ⊆ T →
            (ContinuousWithinAt f T a ∨ IsEndpoint T a) →
            (ContinuousWithinAt f T b ∨ IsEndpoint T b) → J1TendstoOn a b fs f := by
        as_aux_lemma =>
        intro fs f h a b hab hs ha hb
        unfold J1TendstoOn
        rw [ENNReal.tendsto_nhds_zero]
        intro ε' hε'
        obtain ⟨ε, hε, hεε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ ε' := by
          by_cases htop : ε' = ⊤
          · exact ⟨1, one_pos, by simp [htop]⟩
          · exact ⟨ε'.toReal, ENNReal.toReal_pos hε'.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
        obtain ⟨ε0, p0, p1, hIK⟩ := Kicc a b hab hs
        have hmod : ∀ c, (ContinuousWithinAt f T c ∨ IsEndpoint T c) → ∃ η, 0 < η ∧ (IsEndpoint T c ∨ ∀ s ∈ T, ∀ u ∈ T, |s - c| < η → |u - c| < η → dist (f s) (f u) ≤ ε/2) := by
          intro c hc
          rcases hc with hc | hc
          · obtain ⟨η, hη, h1⟩ := Metric.continuousWithinAt_iff.1 hc (ε/4) (by linarith)
            refine ⟨η, hη, Or.inr fun s hs u hu h2 h3 => ?_⟩
            have a1 := h1 hs (by rwa [Real.dist_eq])
            have a2 := h1 hu (by rwa [Real.dist_eq])
            have := dist_triangle_right (f s) (f u) (f c)
            linarith
          · exact ⟨1, one_pos, Or.inl hc⟩
        obtain ⟨η1, hη1, hA⟩ := hmod a ha
        obtain ⟨η2, hη2, hB⟩ := hmod b hb
        obtain ⟨δ, d0, d1, d2, d3, d4, d5⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε0/2 ∧ δ ≤ ε/2 ∧ δ ≤ η1/4 ∧ δ ≤ η2/4 ∧ δ ≤ 1/2 :=
          ⟨min (ε0/2) (min (ε/2) (min (η1/4) (min (η2/4) (1/2)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))), (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
        filter_upwards [h δ d0 (by linarith)] with n hn
        refine le_trans ?_ hεε'
        obtain ⟨lam, L1, L2, L3⟩ := (hRel _ _ _).1 hn
        have hmv := ((hLam _ _).1 L1).2
        have hsl := ((hLam _ _).1 L1).1
        have hexp : Real.exp δ ≤ 2 := by
          have := Real.exp_bound_div_one_sub_of_interval d0.le (by linarith)
          refine this.trans ?_
          rw [div_le_iff₀ (by linarith)]; linarith
        have hexp2 : 1/2 ≤ Real.exp (-δ) := by
          have := Real.add_one_le_exp (-δ)
          linarith
        obtain ⟨L, hLd⟩ : ∃ L : ℝ → ℝ, ∀ t, L t = max (a + (t-a)/2) (b - 2*(b-t)) := ⟨_, fun _ => rfl⟩
        obtain ⟨U, hUd⟩ : ∃ U : ℝ → ℝ, ∀ t, U t = min (a + 2*(t-a)) (b - (b-t)/2) := ⟨_, fun _ => rfl⟩
        obtain ⟨l, hld⟩ : ∃ l : ℝ → ℝ, ∀ t, l t = min (max (lam t) (L t)) (U t) := ⟨_, fun _ => rfl⟩
        have hLid : ∀ t ∈ Icc a b, L t ≤ t := fun t ht => by rw [hLd]; exact max_le (by linarith only [ht.1]) (by linarith only [ht.2])
        have hUid : ∀ t ∈ Icc a b, t ≤ U t := fun t ht => by rw [hUd]; exact le_min (by linarith only [ht.1]) (by linarith only [ht.2])
        have hla : l a = a := by
          have e1 : L a = a := by simp only [hLd]; rw [max_eq_left] <;> linarith only [hab]
          have e2 : U a = a := by simp only [hUd]; rw [min_eq_left] <;> linarith only [hab]
          simp only [hld, e1, e2]
          exact min_eq_right (le_max_right _ _)
        have hlb : l b = b := by
          have e1 : L b = b := by simp only [hLd]; rw [max_eq_right] <;> linarith only [hab]
          have e2 : U b = b := by simp only [hUd]; rw [min_eq_right] <;> linarith only [hab]
          simp only [hld, e1, e2]
          exact min_eq_right (le_max_right _ _)
        have hlsm : StrictMono l := by
          have s1 : StrictMono L := fun x y hxy => by rw [hLd, hLd]; exact max_lt_max (by linarith only [hxy]) (by linarith only [hxy])
          have s2 : StrictMono U := fun x y hxy => by rw [hUd, hUd]; exact min_lt_min (by linarith only [hxy]) (by linarith only [hxy])
          intro x y hxy
          rw [hld, hld]
          exact min_lt_min (max_lt_max (Lsm _ _ L1 hxy) (s1 hxy)) (s2 hxy)
        have hlc : Continuous l := by
          have := Lcont _ _ L1
          have e : l = fun t => min (max (lam t) (max (a + (t-a)/2) (b - 2*(b-t)))) (min (a + 2*(t-a)) (b - (b-t)/2)) := by
            funext t; rw [hld, hLd, hUd]
          rw [e]
          fun_prop
        have hltc : IsTimeChange a b l := by
          refine ⟨hlsm.strictMonoOn _, hlc.continuousOn, ?_⟩
          apply Subset.antisymm
          · rintro _ ⟨t, ht, rfl⟩
            have m1 := hlsm.monotone ht.1
            have m2 := hlsm.monotone ht.2
            rw [hla] at m1
            rw [hlb] at m2
            exact ⟨m1, m2⟩
          · have := intermediate_value_Icc hab hlc.continuousOn
            rwa [hla, hlb] at this
        have hlI : ∀ t ∈ Icc a b, l t ∈ Icc a b := fun t ht => by
          rw [← hltc.2.2]; exact ⟨t, ht, rfl⟩
        have hlmv : ∀ t ∈ Icc a b, |l t - t| ≤ δ := by
          intro t ht
          have m := abs_le.1 (hmv t)
          refine abs_le.2 ⟨?_, ?_⟩
          · have : t - δ ≤ l t := by rw [hld]; exact le_min (le_max_of_le_left (by linarith only [m.1])) (by linarith only [hUid t ht, d0])
            linarith only [this]
          · have : l t ≤ t + δ := by rw [hld]; exact (min_le_left _ _).trans (max_le (by linarith only [m.2]) (by linarith only [hLid t ht, d0]))
            linarith only [this]
        refine J1b a b ε _ _ l hε hltc fun t ht => ⟨(hlmv t ht).trans (by linarith), ?_⟩
        have hKε : t ∈ K ε0 := hIK ht
        have hlamT : lam t ∈ T := ((hK _ _).1 (Kmove ε0 δ lam p0 p1 d1 L1 L2 t hKε)).1
        have hKδ : t ∈ K δ := by
          obtain ⟨q1, q2, q3⟩ := (hK _ _).1 hKε
          refine (hK _ _).2 ⟨q1, q2.trans (one_div_le_one_div_of_le d0 (by linarith)), fun o o1 o2 => le_trans (by linarith) (q3 o o1 o2)⟩
        have hmain : dist (f (lam t)) (f (l t)) ≤ ε/2 := by
          have mt := abs_le.1 (hmv t)
          have lt' := abs_le.1 (hlmv t ht)
          by_cases cA : (a + (t-a)/2 ≤ lam t ∧ lam t ≤ a + 2*(t-a))
          · by_cases cB : (b - 2*(b-t) ≤ lam t ∧ lam t ≤ b - (b-t)/2)
            · have : l t = lam t := by
                rw [hld, hLd, hUd]
                rw [max_eq_left (max_le cA.1 cB.1), min_eq_left (le_min cA.2 cB.2)]
              rw [this, dist_self]; linarith
            · have htb : b - 2*δ ≤ t := by
                by_contra hc
                exact cB ⟨by linarith only [hc, mt.1, d0], by linarith only [hc, mt.2, d0]⟩
              rcases hB with hB | hB
              · exfalso
                have q := hsl t b ht.2
                rw [L2 b hB] at q
                have z0 : 0 ≤ b - t := sub_nonneg.2 ht.2
                have z1 := mul_le_mul_of_nonneg_right hexp z0
                have z2 := mul_le_mul_of_nonneg_right hexp2 z0
                exact cB ⟨by linarith only [q.2, z1], by linarith only [q.1, z2]⟩
              · exact hB _ hlamT _ (hs (hlI t ht)) (abs_lt.2 ⟨by linarith only [mt.1, htb, d4, d0, hη2], by linarith only [ht.2, mt.2, d4, hη2]⟩) (abs_lt.2 ⟨by linarith only [lt'.1, htb, d4, hη2, d0], by linarith only [ht.2, lt'.2, d4, hη2]⟩)
          · have hta : t ≤ a + 2*δ := by
              by_contra hc
              exact cA ⟨by linarith only [hc, mt.1, d0], by linarith only [hc, mt.2, d0]⟩
            rcases hA with hA | hA
            · exfalso
              have q := hsl a t ht.1
              rw [L2 a hA] at q
              have z0 : 0 ≤ t - a := sub_nonneg.2 ht.1
              have z1 := mul_le_mul_of_nonneg_right hexp z0
              have z2 := mul_le_mul_of_nonneg_right hexp2 z0
              exact cA ⟨by linarith only [q.1, z2], by linarith only [q.2, z1]⟩
            · exact hA _ hlamT _ (hs (hlI t ht)) (abs_lt.2 ⟨by linarith only [ht.1, mt.1, d3, hη1], by linarith only [hta, mt.2, d3, hη1, d0]⟩) (abs_lt.2 ⟨by linarith only [ht.1, lt'.1, d3, hη1], by linarith only [hta, lt'.2, d3, hη1, d0]⟩)
        have := dist_triangle (fs n t) (f (lam t)) (f (l t))
        linarith only [L3 t hKδ, this, hmain, d2]
      have code : ∀ ε, 0 < ε → ∃ F : {f : ℝ → S // IsCadlagOn T f} → ℕ × ℕ × List ℤ × List ℕ, ∀ f g, F f = F g → Rel ε f.1 g.1 := by
        as_aux_lemma =>
        intro ε hε
        by_cases hne : (K ε).Nonempty
        swap
        · exact ⟨fun _ => (0, 0, [], []), fun f g _ => (hRel _ _ _).2 ⟨_, Lid ε hε.le, fun _ _ => rfl, fun t ht => absurd ⟨t, ht⟩ hne⟩⟩
        obtain ⟨a, b, hab, hs, hKab, -, -⟩ := Kcov ε hε hne
        have h1 := fun f : {f : ℝ → S // IsCadlagOn T f} => part f.1 a b (ε/4) f.2 hab hs (by linarith)
        choose k t t0 tk tlt hosc using h1
        have h2 := fun f => gap (t f) (k f) (tlt f)
        choose g hg hgap using h2
        have h3 := fun f => pickδ (g f) ε (k f) (hg f) hε
        choose δ d0 d1 d2 d3 using h3
        have h4 := fun f => exists_nat_one_div_lt (d0 f)
        choose N hN using h4
        have h5 : ∀ (f : {f : ℝ → S // IsCadlagOn T f}) (i : ℕ), ∃ c : ℕ, dist (f.1 (t f i)) (TopologicalSpace.denseSeq S c) < ε/4 := fun f i =>
          (TopologicalSpace.denseRange_denseSeq S).exists_dist_lt _ (by linarith)
        choose c hc using h5
        refine ⟨fun f => (k f, N f, (List.range (k f + 1)).map fun i => ⌊t f i * ((N f : ℝ)+1)⌋, (List.range (k f + 1)).map (c f)), fun f f' hff => ?_⟩
        simp only [Prod.mk.injEq] at hff
        obtain ⟨e1, e2, e3, e4⟩ := hff
        rw [← e1, ← e2] at e3
        rw [← e1] at e4
        have e3' := List.map_inj_left.1 e3
        have e4' := List.map_inj_left.1 e4
        have hclose : ∀ i ≤ k f, |t f i - t f' i| ≤ δ f := by
          intro i hi
          have := e3' i (by simp; omega)
          have h6 := Int.abs_sub_lt_one_of_floor_eq_floor this
          have hNp : (0:ℝ) < (N f : ℝ) + 1 := by positivity
          rw [← sub_mul, abs_mul, abs_of_pos hNp] at h6
          have h7 : |t f i - t f' i| < 1/((N f : ℝ)+1) := by rwa [lt_div_iff₀ hNp]
          linarith [hN f]
        have hcc : ∀ i ≤ k f, c f i = c f' i := fun i hi => e4' i (by simp; omega)
        obtain ⟨lam, L1, L2, L3, L4⟩ := Linterp (t f) (t f') (k f) ε (g f) (δ f) hε (hg f) (hgap f) hclose (d2 f) (d3 f) (by rw [t0, t0]) (by rw [tk, e1, tk])
        have hval : ∀ i ≤ k f, dist (f.1 (t f i)) (f'.1 (t f' i)) ≤ ε/2 := by
          intro i hi
          have q1 := hc f i
          have q2 := hc f' i
          rw [← hcc i hi] at q2
          have := dist_triangle_right (f.1 (t f i)) (f'.1 (t f' i)) (TopologicalSpace.denseSeq S (c f i))
          linarith
        refine (hRel _ _ _).2 ⟨lam, L1, ?_, ?_⟩
        · rintro e (he | he)
          · exact L3 e (by rw [t0]; exact he.2 (hs ⟨le_rfl, hab⟩))
          · exact L4 e (by rw [tk]; exact he.2 (hs ⟨hab, le_rfl⟩))
        · intro s hsK
          have hsI := hKab hsK
          rcases hsI.2.eq_or_lt with h | h
          · have q := hval (k f) le_rfl
            have q2 := L2 (k f) le_rfl
            rw [tk f, ← h] at q q2
            rw [q2]; linarith
          · obtain ⟨i, hi, i1, i2⟩ := find (t f) (k f) s (by rw [t0]; exact hsI.1) (by rw [tk]; exact h)
            have m1 := (Lsm _ _ L1).monotone i1
            have m2 := (Lsm _ _ L1) i2
            rw [L2 i hi.le] at m1
            rw [L2 (i+1) hi] at m2
            have o1 := hosc f i hi s i1 i2
            have o2 := hosc f' i (by omega) _ m1 m2
            have o3 := hval i hi.le
            have r1 := dist_triangle4 (f.1 s) (f.1 (t f i)) (f'.1 (t f' i)) (f'.1 (lam s))
            rw [dist_comm] at o1
            linarith
      have compl : ∀ (fs : ℕ → ℝ → S) (e : ℕ → ℝ), (∀ n, e n = (1/2)^n/8) → (∀ n, IsCadlagOn T (fs n)) → (∀ n, Rel (e n) (fs n) (fs (n+1))) →
          ∃ f, IsCadlagOn T f ∧ ∀ n, Rel (8 * e n) (fs n) f := by
        as_aux_lemma =>
        intro fs e he hfs hR
        have epos : ∀ n, 0 < e n := fun n => by rw [he]; positivity
        have esucc : ∀ n, e (n+1) = e n / 2 := fun n => by rw [he, he, pow_succ]; ring
        have eadd : ∀ n k, e (n+k) = e n * (1/2)^k := fun n k => by rw [he, he, pow_add]; ring
        have ele : ∀ n m, n ≤ m → e m ≤ e n := fun n m h => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [eadd]
          have : ((1:ℝ)/2)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [epos n]
        have e8 : ∀ n, e n ≤ 1/8 := fun n => by
          have := ele 0 n (by omega)
          rw [he 0] at this; linarith
        have esmall : ∀ x, 0 < x → ∃ n, e n < x := fun x hx => by
          obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (show (1/2:ℝ) < 1 by norm_num)
          refine ⟨n, lt_of_le_of_lt ?_ hn⟩
          rw [he]
          have : (0:ℝ) < (1/2)^n := by positivity
          linarith
        choose lam hl hfix hd using fun n => (hRel _ _ _).1 (hR n)
        set Φ : ℕ → ℕ → ℝ → ℝ := fun n k => Nat.rec (fun t => t) (fun k g t => lam (n+k) (g t)) k with hΦ
        have Φ0 : ∀ n t, Φ n 0 t = t := fun n t => rfl
        have Φs : ∀ n k t, Φ n (k+1) t = lam (n+k) (Φ n k t) := fun n k t => rfl
        have Φs' : ∀ n k t, Φ n (k+1) t = Φ (n+1) k (lam n t) := by
          intro n k t
          induction k with
          | zero => rw [Φs, Φ0, Φ0]; rfl
          | succ k ih => rw [Φs, ih, Φs, show n + (k+1) = n + 1 + k by omega]
        have ΦL : ∀ n k, Lam (2 * e n - 2 * e (n+k)) (Φ n k) := by
          intro n k
          induction k with
          | zero => have := Lid 0 le_rfl; simpa [hΦ] using this
          | succ k ih =>
            have := Lcomp _ _ _ _ ih (hl (n+k))
            have e1 : 2 * e n - 2 * e (n+(k+1)) = 2 * e n - 2 * e (n+k) + e (n+k) := by
              rw [← add_assoc, esucc]; ring
            rw [e1]; exact this
        have ΦL2 : ∀ n k, Lam (2 * e n) (Φ n k) := fun n k => Lmono _ _ _ (by linarith [epos (n+k)]) (ΦL n k)
        have Φc : ∀ n t, ∃ z, Tendsto (fun k => Φ n k t) atTop (𝓝 z) := by
          intro n t
          refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2) (e n) (by norm_num) fun k => ?_)
          rw [← eadd, dist_comm, Φs, Real.dist_eq]
          exact ((hLam _ _).1 (hl (n+k))).2 _
        choose μ hμ using Φc
        have μL : ∀ n, Lam (2 * e n) (μ n) := fun n => Llim _ _ _ (ΦL2 n) (hμ n)
        have μs : ∀ n t, μ (n+1) (lam n t) = μ n t := by
          intro n t
          refine tendsto_nhds_unique (hμ (n+1) (lam n t)) ?_
          have := (tendsto_add_atTop_iff_nat 1).2 (hμ n t)
          simpa only [Φs'] using this
        have Φfix : ∀ n k c, IsEndpoint T c → Φ n k c = c := by
          intro n k c hc
          induction k with
          | zero => rfl
          | succ k ih => rw [Φs, ih, hfix _ _ hc]
        have μfix : ∀ n c, IsEndpoint T c → μ n c = c := by
          intro n c hc
          refine tendsto_nhds_unique (hμ n c) ?_
          simp only [Φfix n _ c hc]; exact tendsto_const_nhds
        choose ν νL ν1 ν2 using fun n => Linv _ _ (μL n)
        have νfix : ∀ n c, IsEndpoint T c → ν n c = c := fun n c hc => by
          have := ν2 n c; rwa [μfix n c hc] at this
        have νs : ∀ n t, lam n (ν n t) = ν (n+1) t := by
          intro n t
          rw [← ν2 (n+1) (lam n (ν n t)), μs, ν1]
        have νK : ∀ n m, n ≤ m → ∀ t ∈ K (4 * e n), ν m t ∈ K (2 * e m) := by
          intro n m hnm t ht
          have h1 : t ∈ K (4 * e m) := Kanti _ _ (by linarith [epos m]) (by linarith [ele n m hnm]) ht
          have := Kmove (4 * e m) (2 * e m) (ν m) (by linarith [epos m]) (by linarith [e8 m]) (by linarith) (νL m) (νfix m) t h1
          rwa [show 4 * e m / 2 = 2 * e m by ring] at this
        set y : ℕ → ℝ → S := fun n t => fs n (ν n t) with hy
        have ystep : ∀ n t, t ∈ K (4 * e n) → ∀ k, dist (y (n+k) t) (y (n+k+1) t) ≤ e n * (1/2)^k := by
          intro n t ht k
          rw [← eadd]
          have h1 := Kanti _ (e (n+k)) (epos _) (by linarith [epos (n+k)]) (νK n (n+k) (by omega) t ht)
          have := hd (n+k) _ h1
          rwa [νs] at this
        have exK : ∀ t ∈ T, ∃ n, ∃ η, 0 < η ∧ ∀ s ∈ T, |s - t| < η → s ∈ K (4 * e n) := by
          intro t ht
          obtain ⟨ε0, p0, _, η, hη, h1⟩ := Kex t ht
          obtain ⟨n, hn⟩ := esmall (ε0/4) (by linarith)
          exact ⟨n, η, hη, fun s hs h2 => Kanti _ _ (by linarith [epos n]) (by linarith) (h1 s hs h2)⟩
        have : ∀ t, ∃ z, t ∈ T → Tendsto (fun n => y n t) atTop (𝓝 z) := by
          intro t
          by_cases ht : t ∈ T
          · obtain ⟨n, η, hη, h1⟩ := exK t ht
            have h2 := ystep n t (h1 t ht (by simpa using hη))
            obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun k => y (n+k) t) (1/2) (e n) (by norm_num) h2)
            refine ⟨z, fun _ => (tendsto_add_atTop_iff_nat n).1 ?_⟩
            simpa only [add_comm] using hz
          · exact ⟨fs 0 0, fun h => absurd h ht⟩
        choose f hf using this
        have KT : ∀ ε t, t ∈ K ε → t ∈ T := fun ε t h => ((hK _ _).1 h).1
        have ylim : ∀ n t, t ∈ K (4 * e n) → dist (y n t) (f t) ≤ 2 * e n := by
          intro n t ht
          have hz : Tendsto (fun k => y (n+k) t) atTop (𝓝 (f t)) := by
            have := (tendsto_add_atTop_iff_nat n).2 (hf t (KT _ _ ht))
            simpa only [add_comm] using this
          have := dist_le_of_le_geometric_of_tendsto₀ (f := fun k => y (n+k) t) (1/2) (e n) (by norm_num) (ystep n t ht) hz
          simp only [add_zero] at this
          have e1 : e n / (1 - 1/2) = 2 * e n := by ring
          rw [e1] at this
          exact this
        refine ⟨f, ?_, ?_⟩
        · intro t ht
          obtain ⟨n0, η, hη, hnK⟩ := exK t ht
          have hev : ∀ n, n0 ≤ n → ∀ A : Set ℝ, ∀ᶠ s in 𝓝[T ∩ A] t, s ∈ T ∩ A ∧ s ∈ K (4 * e n) := by
            intro n hn A
            have h1 : ∀ᶠ s in 𝓝[T ∩ A] t, |s - t| < η := by
              refine nhdsWithin_le_nhds ?_
              have := Metric.ball_mem_nhds t hη
              filter_upwards [this] with s hs
              rwa [Metric.mem_ball, Real.dist_eq] at hs
            filter_upwards [h1, self_mem_nhdsWithin] with s h1 h2
            exact ⟨h2, Kanti _ _ (by linarith [epos n]) (by linarith [ele n0 n hn]) (hnK s h2.1 h1)⟩
          have hn3 : ∀ ε, 0 < ε → ∃ n, n0 ≤ n ∧ 2 * e n < ε := by
            intro ε hε
            obtain ⟨n, hn⟩ := esmall (ε/2) (by linarith)
            refine ⟨max n0 n, le_max_left _ _, ?_⟩
            linarith [ele n (max n0 n) (le_max_right _ _)]
          have νT : ∀ n, n0 ≤ n → ∀ s ∈ K (4 * e n), ν n s ∈ T := fun n hn s hs => KT _ _ (νK n n le_rfl s hs)
          have htK : ∀ n, n0 ≤ n → t ∈ K (4 * e n) := fun n hn =>
            Kanti _ _ (by linarith [epos n]) (by linarith [ele n0 n hn]) (hnK t ht (by simpa using hη))
          constructor
          · unfold ContinuousWithinAt
            rw [Metric.tendsto_nhds]
            intro ε hε
            obtain ⟨n, hn, hne⟩ := hn3 (ε/3) (by linarith)
            have hm : Tendsto (ν n) (𝓝[T ∩ Ici t] t) (𝓝[T ∩ Ici (ν n t)] (ν n t)) := by
              refine tendsto_nhdsWithin_iff.2 ⟨((Lcont _ _ (νL n)).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
              filter_upwards [hev n hn (Ici t)] with s hs
              exact ⟨νT n hn s hs.2, (Lsm _ _ (νL n)).monotone hs.1.2⟩
            have hc := (hfs n (ν n t) (νT n hn t (htK n hn))).1.tendsto.comp hm
            filter_upwards [(Metric.tendsto_nhds.1 hc) (ε/3) (by linarith), hev n hn (Ici t)] with s h1 h2
            have a1 := ylim n s h2.2
            have a2 := ylim n t (htK n hn)
            have h1' : dist (y n s) (y n t) < ε/3 := h1
            have := dist_triangle4 (f s) (y n s) (y n t) (f t)
            rw [dist_comm] at a1
            linarith
          · rcases eq_or_neBot (𝓝[T ∩ Iio t] t) with hb | hb
            · exact ⟨fs 0 0, by rw [hb]; exact tendsto_bot⟩
            have hC : Cauchy (map f (𝓝[T ∩ Iio t] t)) := by
              rw [Metric.cauchy_iff]
              refine ⟨inferInstance, fun ε hε => ?_⟩
              obtain ⟨n, hn, hne⟩ := hn3 (ε/4) (by linarith)
              have hm : Tendsto (ν n) (𝓝[T ∩ Iio t] t) (𝓝[T ∩ Iio (ν n t)] (ν n t)) := by
                refine tendsto_nhdsWithin_iff.2 ⟨((Lcont _ _ (νL n)).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
                filter_upwards [hev n hn (Iio t)] with s hs
                exact ⟨νT n hn s hs.2, (Lsm _ _ (νL n)) hs.1.2⟩
              obtain ⟨l, hl'⟩ := (hfs n (ν n t) (νT n hn t (htK n hn))).2
              have hc := hl'.comp hm
              have hset := ((Metric.tendsto_nhds.1 hc) (ε/4) (by linarith)).and (hev n hn (Iio t))
              refine ⟨f '' {s | dist ((fs n ∘ ν n) s) l < ε/4 ∧ s ∈ T ∩ Iio t ∧ s ∈ K (4 * e n)}, image_mem_map hset, ?_⟩
              rintro _ ⟨s, ⟨s1, _, s2⟩, rfl⟩ _ ⟨u, ⟨u1, _, u2⟩, rfl⟩
              have a1 := ylim n s s2
              have a2 := ylim n u u2
              have s1' : dist (y n s) l < ε/4 := s1
              have u1' : dist (y n u) l < ε/4 := u1
              have b1 := dist_triangle4 (f s) (y n s) (y n u) (f u)
              have b2 := dist_triangle_right (y n s) (y n u) l
              rw [dist_comm] at a1
              linarith
            obtain ⟨l, hl'⟩ := CompleteSpace.complete hC
            exact ⟨l, hl'⟩
        · intro n
          refine (hRel _ _ _).2 ⟨μ n, Lmono _ _ _ (by linarith [epos n]) (μL n), μfix n, fun t ht => ?_⟩
          have := Kmove (8 * e n) (2 * e n) (μ n) (by linarith [epos n]) (by linarith [e8 n]) (by linarith [epos n]) (μL n) (μfix n) t ht
          rw [show 8 * e n / 2 = 4 * e n by ring] at this
          have h1 := ylim n _ this
          simp only [hy, ν2] at h1
          linarith [epos n]
      have sep : ∀ f g : ℝ → S, IsCadlagOn T f → IsCadlagOn T g → (∀ ε, 0 < ε → ε ≤ 1 → Rel ε f g) → ∀ t ∈ T, f t = g t := by
        as_aux_lemma =>
        intro f g hf hg h t ht
        by_cases hgr : IsGreatest T t
        · refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
          obtain ⟨ε0, p0, p1, η, hη, hKn⟩ := Kex t ht
          have htK := hKn t ht (by simpa using hη)
          obtain ⟨l, _, hfix, hd⟩ := (hRel _ _ _).1 (h (min ε ε0) (lt_min hε p0) ((min_le_right _ _).trans p1))
          have := hd t (Kanti _ _ (lt_min hε p0) (min_le_right _ _) htK)
          rw [hfix t (Or.inr hgr)] at this
          rw [zero_add]; exact this.trans (min_le_left _ _)
        · have : ∃ u ∈ T, t < u := by
            by_contra hc
            push Not at hc
            exact hgr ⟨ht, hc⟩
          obtain ⟨u, hu, htu⟩ := this
          refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
          obtain ⟨η1, q1, r1⟩ := Metric.continuousWithinAt_iff.1 (hf t ht).1 (ε/3) (by linarith)
          obtain ⟨η2, q2, r2⟩ := Metric.continuousWithinAt_iff.1 (hg t ht).1 (ε/3) (by linarith)
          obtain ⟨η, hη, w1, w2, w3⟩ : ∃ η, 0 < η ∧ η ≤ η1/2 ∧ η ≤ η2/2 ∧ η ≤ (u-t)/2 :=
            ⟨min (η1/2) (min (η2/2) ((u-t)/2)), lt_min (by linarith) (lt_min (by linarith) (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
          have hsT : t + η/2 ∈ T := hT.out ht hu ⟨by linarith, by linarith⟩
          obtain ⟨ε0, p0, p1, η', hη', hKn⟩ := Kex _ hsT
          have hsK := hKn _ hsT (by simpa using hη')
          obtain ⟨δ, d0, d1, d2, d3⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε/3 ∧ δ ≤ ε0 ∧ δ ≤ η/2 := ⟨min (ε/3) (min ε0 (η/2)), lt_min (by linarith) (lt_min p0 (by linarith)), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
          obtain ⟨l, hl, hfix, hd⟩ := (hRel _ _ _).1 (h δ d0 (by linarith))
          have a1 := hd _ (Kanti _ _ d0 d2 hsK)
          have a2 := abs_le.1 (((hLam _ _).1 hl).2 (t + η/2))
          have lT : l (t + η/2) ∈ T := hT.out ht hu ⟨by linarith, by linarith⟩
          have a3 := r1 (x := t + η/2) ⟨hsT, by simp; linarith⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          have a4 := r2 (x := l (t + η/2)) ⟨lT, by simp; linarith⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
          have := dist_triangle4 (f t) (f (t + η/2)) (g (l (t+η/2))) (g t)
          rw [dist_comm] at a3
          linarith
      have polishAbs : ∀ {α : Type _} (E : ℕ → Set (α × α)) (Sq : (ℕ → α) → α → Prop)
        (hrefl : ∀ n x, (x, x) ∈ E n) (hsymm : ∀ n x y, (x, y) ∈ E (n+1) → (y, x) ∈ E n)
        (hcomp : ∀ n x y z, (x, y) ∈ E (n+1) → (y, z) ∈ E (n+1) → (x, z) ∈ E n)
        (hsep : ∀ x y, (∀ n, (x, y) ∈ E n) → x = y)
        (hcode : ∀ n, ∃ F : α → ℕ × ℕ × List ℤ × List ℕ, ∀ x y, F x = F y → (x, y) ∈ E n)
        (hcompl : ∀ u : ℕ → α, (∀ n, (u n, u (n+1)) ∈ E (n+3)) → ∃ a, ∀ n, (u (n+1), a) ∈ E n)
        (hs1 : ∀ xs x, Sq xs x → ∀ n, ∀ᶠ m in atTop, (x, xs m) ∈ E n)
        (hs2 : ∀ xs x, (∀ n, ∀ᶠ m in atTop, (xs m, x) ∈ E n) → Sq xs x), @PolishSpace α (TopologicalSpace.generateFrom {U | ∀ xs x, Sq xs x → x ∈ U → ∀ᶠ n in atTop, xs n ∈ U}) := by
        as_aux_lemma =>
        intro α E Sq hrefl hsymm hcomp hsep hcode hcompl hs1 hs2
        have hsucc : ∀ n, E (n+1) ⊆ E n := fun n p hp => hcomp n p.1 p.2 p.2 hp (hrefl _ _)
        have hanti : Antitone E := antitone_nat_of_succ_le hsucc
        let B : FilterBasis (α × α) :=
          { sets := range E
            nonempty := ⟨_, ⟨0, rfl⟩⟩
            inter_sets := by
              rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
              exact ⟨E (max n m), ⟨_, rfl⟩, subset_inter (hanti (le_max_left _ _)) (hanti (le_max_right _ _))⟩ }
        have core : ∃ u : UniformSpace α, (@uniformity α u).HasBasis (fun _ : ℕ => True) E := by
          let c : UniformSpace.Core α := UniformSpace.Core.mkOfBasis B
            (by rintro _ ⟨n, rfl⟩ x; exact hrefl n x)
            (by rintro _ ⟨n, rfl⟩; exact ⟨E (n+1), ⟨_, rfl⟩, fun p hp => hsymm n p.1 p.2 hp⟩)
            (by
              rintro _ ⟨n, rfl⟩
              refine ⟨E (n+1), ⟨_, rfl⟩, ?_⟩
              rintro ⟨x, z⟩ ⟨y, h1, h2⟩
              exact hcomp n x y z h1 h2)
          refine ⟨UniformSpace.ofCore c, ⟨fun s => ?_⟩⟩
          have : s ∈ B.filter ↔ ∃ i ∈ B, i ⊆ s := B.mem_filter_iff
          constructor
          · intro h
            obtain ⟨_, ⟨n, rfl⟩, h⟩ := this.1 h
            exact ⟨n, trivial, h⟩
          · rintro ⟨n, -, h⟩
            exact this.2 ⟨_, ⟨n, rfl⟩, h⟩
        obtain ⟨u, hu⟩ := core
        have htop : TopologicalSpace.generateFrom {U | ∀ xs x, Sq xs x → x ∈ U → ∀ᶠ n in atTop, xs n ∈ U} = u.toTopologicalSpace := by
          have cg : (@uniformity α u).IsCountablyGenerated := hu.isCountablyGenerated
          apply le_antisymm
          · intro U hU
            refine TopologicalSpace.GenerateOpen.basic _ ?_
            intro xs x hx hxU
            have h1 : U ∈ @nhds α u.toTopologicalSpace x := hU.mem_nhds hxU
            have h2 : Tendsto xs atTop (@nhds α u.toTopologicalSpace x) := by
              rw [Uniform.tendsto_nhds_right, hu.tendsto_right_iff]
              exact fun n _ => hs1 xs x hx n
            exact h2 h1
          · refine le_generateFrom fun U hU => ?_
            rw [← isClosed_compl_iff]
            refine IsSeqClosed.isClosed fun xs x hxs hx => ?_
            intro hxU
            have h3 : Sq xs x := hs2 xs x fun n => by
              rw [Uniform.tendsto_nhds_left, hu.tendsto_right_iff] at hx
              exact hx n trivial
            obtain ⟨n, hn⟩ := (hU xs x h3 hxU).exists
            exact hxs n hn
        rw [htop]
        clear htop hs1 hs2
        have cg : (@uniformity α u).IsCountablyGenerated := hu.isCountablyGenerated
        have t0 : T0Space α := by
          rw [t0Space_iff_uniformity]
          exact fun x y h => hsep x y fun n => h _ (hu.mem_of_mem trivial)
        have cs : CompleteSpace α := by
          refine UniformSpace.complete_of_convergent_controlled_sequences (fun n => E (n+3)) (fun n => hu.mem_of_mem trivial) fun v hv => ?_
          obtain ⟨a, ha⟩ := hcompl v fun n => hv n n (n+1) le_rfl (by omega)
          refine ⟨a, ?_⟩
          rw [Uniform.tendsto_nhds_left, hu.tendsto_right_iff]
          intro N _
          filter_upwards [eventually_ge_atTop (N+1)] with m hm
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
          have := ha (N + k)
          rw [show N + 1 + k = N + k + 1 by omega]
          exact hanti (by omega) this
        have sc : SecondCountableTopology α := by
          let _ := UniformSpace.pseudoMetricSpace α
          refine Metric.secondCountable_of_countable_discretization fun ε hε => ?_
          obtain ⟨n, -, hn⟩ := hu.mem_iff.1 (Metric.dist_mem_uniformity hε)
          obtain ⟨F, hF⟩ := hcode n
          exact ⟨ℕ × ℕ × List ℤ × List ℕ, inferInstance, F, fun x y h => (le_of_lt (hn (hF x y h)))⟩
        infer_instance
      have Rcongr : ∀ ε f f' g g', 0 < ε → ε ≤ 1 → (∀ t ∈ T, f t = f' t) → (∀ t ∈ T, g t = g' t) → Rel (ε/2) f g → Rel ε f' g' := by
        as_aux_lemma =>
        intro ε f f' g g' h0 h1 hf hg h
        obtain ⟨l, hl, hfix, hd⟩ := (hRel _ _ _).1 h
        refine (hRel _ _ _).2 ⟨l, Lmono _ _ _ (by linarith) hl, hfix, fun t ht => ?_⟩
        have a1 := ((hK _ _).1 ht).1
        have a2 := ((hK _ _).1 (Kmove ε (ε/2) l h0 h1 le_rfl hl hfix t ht)).1
        have a3 := hd t (Kanti ε (ε/2) (by linarith) (by linarith) ht)
        rw [hf t a1, hg _ a2] at a3
        linarith
      have hcadPath : ∀ f : ℝ → S, IsCadlagOn T f → PathProperty T (fun t : T => f t) := by
        as_aux_lemma =>
        intro f hf U hU g hg t ht
        obtain ⟨h1, l, h2⟩ := hf t (hU ht)
        refine ⟨?_, l, ?_⟩
        · exact (h1.mono (inter_subset_inter_left _ hU)).congr (fun u hu => hg u hu.1) (hg t ht)
        · refine (h2.mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ hU))).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact (hg u hu.1).symm
      obtain ⟨s0⟩ := id hSne
      classical
      obtain ⟨ex, hex⟩ : ∃ ex : DPath T S → ℝ → S, ∀ x t (ht : t ∈ T), ex x t = x.1 ⟨t, ht⟩ :=
        ⟨fun x t => if h : t ∈ T then x.1 ⟨t, h⟩ else s0, fun x t ht => by simp [ht]⟩
      have hcad : ∀ x, IsCadlagOn T (ex x) := fun x => x.2 T subset_rfl (ex x) (fun t ht => hex x t ht)
      have hp0 : ∀ n : ℕ, (0:ℝ) < (1/2)^n := fun n => by positivity
      have hp1 : ∀ n : ℕ, ((1:ℝ)/2)^n ≤ 1 := fun n => pow_le_one₀ (by norm_num) (by norm_num)
      have hps : ∀ n : ℕ, ((1:ℝ)/2)^(n+1) = (1/2)^n/2 := fun n => by rw [pow_succ]; ring
      have hsmall : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ((1:ℝ)/2)^n < ε := fun ε hε => exists_pow_lt_of_lt_one hε (by norm_num)
      refine polishAbs (fun n => {p : DPath T S × DPath T S | Rel ((1/2)^n) (ex p.1) (ex p.2)}) PathSeq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact fun n x => Rrefl _ _ (hp0 n)
      · intro n x y h
        have h' : Rel ((1/2)^(n+1)) (ex x) (ex y) := h
        rw [hps] at h'
        exact Rsymm _ _ _ (hp0 n) (hp1 n) h'
      · intro n x y z h1 h2
        have h1' : Rel ((1/2)^(n+1)) (ex x) (ex y) := h1
        have h2' : Rel ((1/2)^(n+1)) (ex y) (ex z) := h2
        rw [hps] at h1' h2'
        exact Rcomp _ _ _ _ (hp0 n) (hp1 n) h1' h2'
      · intro x y h
        have := sep (ex x) (ex y) (hcad x) (hcad y) (fun ε h0 _ => by
          obtain ⟨n, hn⟩ := hsmall ε h0
          exact Rmono _ _ _ _ (hp0 n) hn.le (h n))
        refine Subtype.ext (funext fun t => ?_)
        have h2 := this t.1 t.2
        rw [hex x _ t.2, hex y _ t.2] at h2
        exact h2
      · intro n
        obtain ⟨F, hF⟩ := code _ (hp0 n)
        exact ⟨fun x => F ⟨ex x, hcad x⟩, fun x y h => hF _ _ h⟩
      · intro u hu
        obtain ⟨f, hf, hR⟩ := compl (fun n => ex (u n)) (fun n => (1/2)^n/8) (fun _ => rfl) (fun n => hcad _) (fun n => by
          have : Rel ((1/2)^(n+3)) (ex (u n)) (ex (u (n+1))) := hu n
          have e : ((1:ℝ)/2)^(n+3) = (1/2)^n/8 := by rw [pow_add]; ring
          rwa [e] at this)
        refine ⟨⟨fun t => f t, hcadPath f hf⟩, fun n => ?_⟩
        have h1 := hR (n+1)
        have e : 8 * (((1:ℝ)/2)^(n+1)/8) = (1/2)^n/2 := by rw [pow_succ]; ring
        simp only [e] at h1
        exact Rcongr _ _ _ _ _ (hp0 n) (hp1 n) (fun _ _ => rfl) (fun t ht => by rw [hex _ t ht]) h1
      · intro xs x hx n
        obtain ⟨fs, f, h1, h2, h3, -⟩ := hx
        filter_upwards [fromJ1 fs f h3 ((1/2)^n/2) (by linarith [hp0 n])] with m hm
        exact Rcongr _ _ _ _ _ (hp0 n) (hp1 n) (fun t ht => by rw [hex x t ht, h2 t ht]) (fun t ht => by rw [hex _ t ht, h1 m t ht]) hm
      · intro xs x h
        have key := toJ1 (fun n => ex (xs n)) (ex x) (fun ε h0 _ => by
          obtain ⟨n, hn⟩ := hsmall ε h0
          filter_upwards [h n] with m hm
          exact Rmono _ _ _ _ (hp0 n) hn.le hm)
        refine ⟨fun n => ex (xs n), ex x, fun n t ht => hex _ t ht, fun t ht => hex _ t ht, ⟨fun n => hcad _, hcad x, key⟩, ?_⟩
        intro a ha hc
        exact key a a le_rfl (fun u hu => by rw [Icc_self] at hu; rw [hu]; exact ha) hc hc
