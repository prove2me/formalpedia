-- Prove2me | solution 1 for ReedGGN.Regulator.Supplement.corollary_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T08:05:30.20385+00:00
-- url     : https://prove2.me/submissions/558b4e18-af48-4f77-b7f0-fee44b77604d

import Mathlib
import Definitions.hex_4c.hex_34.Def_ReedGGN_Regulator_Supplement_Drivers

open MeasureTheory ProbabilityTheory Filter Topology

open scoped NNReal ENNReal

open ReedGGN
open ReedGGN.Regulator
open ReedGGN.Regulator.Supplement
set_option maxHeartbeats 0

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ μ₀ : Measure ℝ) (q : QueueFamily Ω P μ μ₀)
    (ρ : ℕ → ℝ) (β : ℝ) (ξ : Ω → RPath)
    (hHT : HeavyTraffic q ρ β ξ) (heq : EquilibriumResidual μ μ₀)
    (hinit : WeakJ1 P P (fun n ω => scalar (q0bar q n ω)) (fun _ => scalar 1)) :
    WeakJ1 P P (fun n ω => one (qbar q n ω)) (fun _ => one (fun _ => 1)) := by

      (open ReedGGN.SystemEq in
        classical
        let CD : RPath → Prop := KurtzProtter91.Integrals.IsCadlag
        letI : IsProbabilityMeasure μ := q.service_law.1
        letI : IsProbabilityMeasure μ₀ := q.residual_law.1
        have hcount (p : SamplePath) (t : ℝ) (i : ℕ) (hi : 1 ≤ i) :
            p.τ i ≤ t ↔ i ≤ p.A t := by
          let s := (p.τ_finite t).toFinset
          have hs : p.A t = s.card := Nat.card_eq_card_finite_toFinset _
          have hmem (j : ℕ) : j ∈ s ↔ 1 ≤ j ∧ p.τ j ≤ t := by simp [s]
          rw [hs]
          constructor
          · intro hit
            have hsub : Finset.Icc 1 i ⊆ s := by
              intro j hj
              obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
              exact (hmem j).mpr ⟨h1, (p.τ_mono h2).trans hit⟩
            have hc := Finset.card_le_card hsub
            simpa using hc
          · intro hit
            by_contra hnot
            have hsub : s ⊆ Finset.Icc 1 (i - 1) := by
              intro j hj
              obtain ⟨h1, h2⟩ := (hmem j).mp hj
              refine Finset.mem_Icc.mpr ⟨h1, ?_⟩
              have : j < i := by
                by_contra h
                exact hnot ((p.τ_mono (by omega)).trans h2)
              omega
            have hc := Finset.card_le_card hsub
            simp only [Nat.card_Icc] at hc
            omega
        have hmapupdate {α : Type} [Fintype α] [DecidableEq α] (a : α → ℝ) (u : α) (v : ℝ) :
            Finset.univ.val.map (Function.update a u v) =
              v ::ₘ (Finset.univ.val.map a).erase (a u) := by
          have hdecomp : (Finset.univ : Finset α).val =
              u ::ₘ (Finset.univ.erase u).val := by
            rw [← Finset.insert_val_of_notMem (by simp),
              Finset.insert_erase (Finset.mem_univ u)]
          rw [hdecomp, Multiset.map_cons, Function.update_self,
            ← Multiset.map_erase_of_mem a (u ::ₘ (Finset.univ.erase u).val) (by simp)]
          simp only [Multiset.erase_cons_head]
          congr 1
          exact Multiset.map_congr rfl (fun i hi => Function.update_of_ne
            (Finset.ne_of_mem_erase (show i ∈ Finset.univ.erase u from hi)) v a)
        have hheap {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] [DecidableEq γ]
            (a : ℕ → α → ℝ) (b : ℕ → γ → ℝ)
            (sa : ℕ → α) (sb : ℕ → γ)
            (r r' e e' v : ℕ → ℝ) (K : ℕ)
            (hstart : Finset.univ.val.map (a 0) = Finset.univ.val.map (b 0))
            (hma : ∀ j i, a j (sa j) ≤ a j i)
            (hmb : ∀ j i, b j (sb j) ≤ b j i)
            (hea : ∀ j, e j = max (r j) (a j (sa j)))
            (heb : ∀ j, e' j = max (r' j) (b j (sb j)))
            (hua : ∀ j, a (j + 1) = Function.update (a j) (sa j) (e j + v j))
            (hub : ∀ j, b (j + 1) = Function.update (b j) (sb j) (e' j + v j))
            (hr : ∀ j, j < K → r j = r' j) :
            ∀ j, j ≤ K → Finset.univ.val.map (a j) = Finset.univ.val.map (b j) ∧
              (j < K → e j = e' j) := by
          have hmin (j : ℕ) (h : Finset.univ.val.map (a j) = Finset.univ.val.map (b j)) :
              a j (sa j) = b j (sb j) := by
            apply le_antisymm
            · have hm : b j (sb j) ∈ Finset.univ.val.map (a j) := by
                rw [h]
                exact Multiset.mem_map.mpr ⟨sb j, by simp, rfl⟩
              obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
              rw [← hi]
              exact hma j i
            · have hm : a j (sa j) ∈ Finset.univ.val.map (b j) := by
                rw [← h]
                exact Multiset.mem_map.mpr ⟨sa j, by simp, rfl⟩
              obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
              rw [← hi]
              exact hmb j i
          intro j
          induction j with
          | zero =>
            intro hj
            exact ⟨hstart, fun h => by rw [hea, heb, hr 0 h, hmin 0 hstart]⟩
          | succ j ih =>
            intro hj
            obtain ⟨hm, he⟩ := ih (by omega)
            have hej : e j = e' j := he (by omega)
            have hm' : Finset.univ.val.map (a (j + 1)) = Finset.univ.val.map (b (j + 1)) := by
              rw [hua, hub, hmapupdate, hmapupdate, hej, hm, hmin j hm]
            exact ⟨hm', fun h => by rw [hea, heb, hr (j + 1) h, hmin (j + 1) hm']⟩
        have hinitialmap {N M C D : ℕ} (hN : N = M) (hC : C = D)
            (r r' : ℕ → ℝ) (hr : r = r') :
            (Finset.univ : Finset (Fin N)).val.map
                (fun s => if s.val < min C N then r (s.val + 1) else 0) =
              (Finset.univ : Finset (Fin M)).val.map
                (fun s => if s.val < min D M then r' (s.val + 1) else 0) := by
          subst M; subst D; subst r'; rfl
        have hentryEq (p p' : SamplePath)
            (hp : IsFCFS p) (hp' : IsFCFS p')
            (hN : p.N = p'.N) (hC : p.Q₀ = p'.Q₀)
            (hr : p.ηt = p'.ηt) (hf : p.η = p'.η)
            (K : ℕ) (hτ : ∀ i, 1 ≤ i → i ≤ K → p.τ i = p'.τ i) :
            ∀ j, j < p.Q₀ - p.N + K → entry p j = entry p' j := by
          obtain ⟨_, _, _, _, a, av, ha0, ham, hae, hau⟩ := hp
          obtain ⟨_, _, _, _, b, bv, hb0, hbm, hbe, hbu⟩ := hp'
          have hstart : Finset.univ.val.map (av 0) = Finset.univ.val.map (bv 0) := by
            rw [show av 0 = _ from funext ha0, show bv 0 = _ from funext hb0]
            exact hinitialmap hN hC _ _ hr
          have hread : ∀ j, j < p.Q₀ - p.N + K → ready p j = ready p' j := by
            intro j hj
            simp only [ready, ← hN, ← hC]
            split_ifs with h
            · rfl
            · exact hτ _ (by omega) (by omega)
          have hav : ∀ j, av (j + 1) = Function.update (av j) (a j)
              (entry p j + p.η (j + 1)) := by
            intro j
            ext i
            rw [hau]
            by_cases h : i = a j <;> simp [h]
          have hbv : ∀ j, bv (j + 1) = Function.update (bv j) (b j)
              (entry p' j + p.η (j + 1)) := by
            intro j
            ext i
            rw [hbu, hf]
            by_cases h : i = b j <;> simp [h]
          intro j hj
          exact (hheap av bv a b (ready p) (ready p') (entry p) (entry p')
            (fun j => p.η (j + 1)) (p.Q₀ - p.N + K) hstart ham hbm hae hbe hav hbv hread
            j (by omega)).2 hj
        have hτEq (p p' : SamplePath) (T : ℝ)
            (hA : ∀ s, 0 ≤ s → s ≤ T → p.A s = p'.A s) :
            ∀ i, 1 ≤ i → i ≤ p.A T → p.τ i = p'.τ i := by
          intro i hi hit
          have hnonneg (z : SamplePath) : 0 ≤ z.τ i := by
            simpa only [z.τ_zero] using z.τ_mono (Nat.zero_le i)
          have hτt : p.τ i ≤ T := (hcount p T i hi).mpr hit
          have hT : 0 ≤ T := (hnonneg p).trans hτt
          have hτt' : p'.τ i ≤ T := (hcount p' T i hi).mpr (by rwa [← hA T hT le_rfl])
          apply le_antisymm
          · apply (hcount p (p'.τ i) i hi).mpr
            rw [hA _ (hnonneg p') hτt']
            exact (hcount p' (p'.τ i) i hi).mp le_rfl
          · apply (hcount p' (p.τ i) i hi).mpr
            rw [← hA _ (hnonneg p) hτt]
            exact (hcount p (p.τ i) i hi).mp le_rfl
        have hQEq (p p' : SamplePath)
            (hp : IsFCFS p) (hp' : IsFCFS p')
            (hN : p.N = p'.N) (hC : p.Q₀ = p'.Q₀)
            (hr : p.ηt = p'.ηt) (hf : p.η = p'.η)
            (T t : ℝ) (ht : 0 ≤ t) (htT : t ≤ T)
            (hA : ∀ s, 0 ≤ s → s ≤ T → p.A s = p'.A s) :
            Q p t = Q p' t := by
          have he := hentryEq p p' hp hp' hN hC hr hf (p.A T) (hτEq p p' T hA)
          have hwt : ∀ i ∈ Finset.Icc 1 (p.Q₀ - p.N), p.wt i = p'.wt i := by
            intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
            have hei := he (i - 1) (by omega)
            simpa only [entry, if_pos (show i - 1 < p.Q₀ - p.N by omega),
              ← hC, ← hN, Nat.sub_add_cancel hi1] using hei
          have hat : ∀ i ∈ Finset.Icc 1 (p.A t),
              p.τ i + p.w i = p'.τ i + p'.w i := by
            intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
            have hiT : i ≤ p.A T := (hcount p T i hi1).mp
              (((hcount p t i hi1).mpr hi2).trans htT)
            have hei := he (p.Q₀ - p.N + i - 1) (by omega)
            have hj : ¬p.Q₀ - p.N + i - 1 < p.Q₀ - p.N := by omega
            have hk : p.Q₀ - p.N + i - 1 + 1 - (p.Q₀ - p.N) = i := by omega
            simpa only [entry, ← hC, ← hN, if_neg hj, hk] using hei
          unfold Q
          have h1 : ((Finset.Icc 1 (min p.Q₀ p.N)).filter (fun i => t < p.ηt i)) =
              ((Finset.Icc 1 (min p'.Q₀ p'.N)).filter (fun i => t < p'.ηt i)) := by
            rw [hC, hN, hr]
          have h2 : ((Finset.Icc 1 (p.Q₀ - p.N)).filter (fun i => t < p.wt i + p.η i)) =
              ((Finset.Icc 1 (p'.Q₀ - p'.N)).filter (fun i => t < p'.wt i + p'.η i)) := by
            rw [← hC, ← hN]
            apply Finset.filter_congr
            intro i hi
            rw [hwt i hi, hf]
          have h3 : ((Finset.Icc 1 (p.A t)).filter
                (fun i => t < p.τ i + p.w i + p.η (p.Q₀ - p.N + i))) =
              ((Finset.Icc 1 (p'.A t)).filter
                (fun i => t < p'.τ i + p'.w i + p'.η (p'.Q₀ - p'.N + i))) := by
            rw [← hA t ht htT, ← hC, ← hN]
            apply Finset.filter_congr
            intro i hi
            rw [hat i hi, hf]
          rw [h1, h2, h3]
        have hlocalEq (n : ℕ) (ω : Ω) (hc : ∀ H, IsFCFS (q.sample n ω H))
            (H K : ℕ) (t : ℝ≥0) (htH : (t : ℝ) ≤ H) (htK : (t : ℝ) ≤ K) :
            Q (q.sample n ω H) t =
              Q (q.sample n ω K) t := by
          apply hQEq (q.sample n ω H) (q.sample n ω K) (hc H) (hc K)
            ((q.size n ω H).trans (q.size n ω K).symm)
            ((q.initial_agrees n ω H).trans (q.initial_agrees n ω K).symm)
            (funext fun i => (q.residual_eq n ω H i).trans (q.residual_eq n ω K i).symm)
            (funext fun i => (q.fresh_eq n ω H i).trans (q.fresh_eq n ω K i).symm)
            t t t.coe_nonneg le_rfl
          intro s hs hst
          exact (q.horizon_agrees n ω H ⟨s, hs⟩ (hst.trans htH)).trans
            (q.horizon_agrees n ω K ⟨s, hs⟩ (hst.trans htK)).symm
        have hqbarLocal (n : ℕ) (ω : Ω) (hc : ∀ H, IsFCFS (q.sample n ω H))
            (H : ℕ) (t : ℝ≥0) (htH : (t : ℝ) ≤ H) :
            qbar q n ω t = (Q (q.sample n ω H) t : ℝ) / (n + 1 : ℕ) := by
          unfold qbar localSample
          rw [hlocalEq n ω hc _ H t _ htH]
          exact (Nat.le_ceil (t : ℝ)).trans (by exact_mod_cast Nat.le_succ ⌈(t : ℝ)⌉₊)
        have hcadlag_add (f g : RPath)
            (hf : CD f)
            (hg : CD g) :
            CD (fun t => f t + g t) := by
          refine ⟨fun t => (hf.1 t).add (hg.1 t), ?_⟩
          intro t ht
          obtain ⟨a, ha⟩ := hf.2 t ht
          obtain ⟨b, hb⟩ := hg.2 t ht
          exact ⟨a + b, ha.add hb⟩
        have hcadlag_mul (f g : RPath)
            (hf : CD f)
            (hg : CD g) :
            CD (fun t => f t * g t) := by
          refine ⟨fun t => (hf.1 t).mul (hg.1 t), ?_⟩
          intro t ht
          obtain ⟨a, ha⟩ := hf.2 t ht
          obtain ⟨b, hb⟩ := hg.2 t ht
          exact ⟨a * b, ha.mul hb⟩
        have hcadlag_const (c : ℝ) : CD (fun _ : ℝ≥0 => c) :=
          ⟨fun t => continuousWithinAt_const, fun t _ => ⟨c, tendsto_const_nhds⟩⟩
        have hcadlag_sum {ι : Type} (s : Finset ι) (f : ι → RPath)
            (hf : ∀ i ∈ s, CD (f i)) :
            CD (fun t => ∑ i ∈ s, f i t) := by
          induction s using Finset.induction_on with
          | empty => simpa using hcadlag_const 0
          | @insert i s hi ih =>
            simpa [Finset.sum_insert hi] using hcadlag_add (f i) (fun t => ∑ j ∈ s, f j t)
              (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))
        have hcadlag_step (c : ℝ) :
            CD (fun t : ℝ≥0 => if (t : ℝ) < c then (1 : ℝ) else 0) := by
          constructor
          · intro t
            by_cases h : (t : ℝ) < c
            · apply (continuousWithinAt_const (b := (1 : ℝ))).congr_of_eventuallyEq
              · filter_upwards [(continuous_subtype_val.continuousAt.eventually_lt_const h).filter_mono
                  nhdsWithin_le_nhds] with s hs
                change (s : ℝ) < c at hs
                simp [hs]
              · simp [h]
            · apply (continuousWithinAt_const (b := (0 : ℝ))).congr
              · intro s hs
                have hs' : (t : ℝ) ≤ s := hs
                simp only [not_lt.mpr ((le_of_not_gt h).trans hs'), if_false]
              · simp [h]
          · intro t ht
            by_cases h : (t : ℝ) ≤ c
            · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
              filter_upwards [self_mem_nhdsWithin] with s hs
              have hs' : (s : ℝ) < t := hs
              simp [hs'.trans_le h]
            · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
              have hc : c < (t : ℝ) := lt_of_not_ge h
              filter_upwards [(continuous_subtype_val.continuousAt.eventually_const_lt hc).filter_mono
                nhdsWithin_le_nhds] with s hs
              change c < (s : ℝ) at hs
              simp [not_lt.mpr hs.le]
        have hcadlag_sub (f g : RPath)
            (hf : CD f)
            (hg : CD g) :
            CD (fun t => f t - g t) := by
          simpa [sub_eq_add_neg] using hcadlag_add f (fun t => (-1) * g t) hf
            (hcadlag_mul _ _ (hcadlag_const (-1)) hg)
        have hfiniteQ (p : SamplePath) (T : ℝ) :
            ∃ g : RPath, CD g ∧
              ∀ t : ℝ≥0, (t : ℝ) ≤ T → g t = (Q p t : ℝ) := by
          let g₁ : RPath := fun t => ∑ i ∈ Finset.Icc 1 (min p.Q₀ p.N),
            if (t : ℝ) < p.ηt i then (1 : ℝ) else 0
          let g₂ : RPath := fun t => ∑ i ∈ Finset.Icc 1 (p.Q₀ - p.N),
            if (t : ℝ) < p.wt i + p.η i then (1 : ℝ) else 0
          let g₃ : RPath := fun t => ∑ i ∈ Finset.Icc 1 (p.A T),
            (1 - if (t : ℝ) < p.τ i then (1 : ℝ) else 0) *
              (if (t : ℝ) < p.τ i + p.w i + p.η (p.Q₀ - p.N + i) then (1 : ℝ) else 0)
          refine ⟨fun t => g₁ t + g₂ t + g₃ t, ?_, ?_⟩
          · exact hcadlag_add _ _ (hcadlag_add _ _
              (hcadlag_sum _ _ (fun i _ => hcadlag_step _))
              (hcadlag_sum _ _ (fun i _ => hcadlag_step _)))
              (hcadlag_sum _ _ (fun i _ => hcadlag_mul _ _
                (hcadlag_sub _ _ (hcadlag_const 1) (hcadlag_step _)) (hcadlag_step _)))
          · intro t ht
            have hfilter : ((Finset.Icc 1 (p.A t)).filter
                (fun i => (t : ℝ) < p.τ i + p.w i + p.η (p.Q₀ - p.N + i))) =
                ((Finset.Icc 1 (p.A T)).filter
                (fun i => p.τ i ≤ t ∧ (t : ℝ) < p.τ i + p.w i + p.η (p.Q₀ - p.N + i))) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨hi1, hi2⟩, hid⟩
                have hit := (hcount p t i hi1).mpr hi2
                exact ⟨⟨hi1, (hcount p T i hi1).mp (hit.trans ht)⟩, hit, hid⟩
              · rintro ⟨⟨hi1, _⟩, hit, hid⟩
                exact ⟨⟨hi1, (hcount p t i hi1).mp hit⟩, hid⟩
            simp only [Q, hfilter, Nat.cast_add, ← Finset.sum_boole]
            change g₁ t + g₂ t + g₃ t = g₁ t + g₂ t + _
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : (t : ℝ) < p.τ i
            · simp [h, not_le.mpr h]
            · simp [h, le_of_not_gt h]
        have hqbarCadlag (n : ℕ) (ω : Ω) (hc : ∀ H, IsFCFS (q.sample n ω H)) :
            CD (qbar q n ω) := by
          have hnear (t : ℝ≥0) : ∃ g : RPath, CD g ∧
              qbar q n ω =ᶠ[𝓝 t] g ∧ qbar q n ω t = g t := by
            obtain ⟨H, hH⟩ := exists_nat_gt (t : ℝ)
            obtain ⟨g, hg, he⟩ := hfiniteQ (q.sample n ω H) H
            refine ⟨fun s => g s * ((n + 1 : ℕ) : ℝ)⁻¹,
              hcadlag_mul _ _ hg (hcadlag_const _), ?_, ?_⟩
            · filter_upwards [continuous_subtype_val.continuousAt.eventually_lt_const hH] with s hs
              change (s : ℝ) < H at hs
              rw [hqbarLocal n ω hc H s hs.le, he s hs.le, div_eq_mul_inv]
            · change qbar q n ω t = g t * _
              rw [hqbarLocal n ω hc H t hH.le, he t hH.le, div_eq_mul_inv]
          constructor
          · intro t
            obtain ⟨g, hg, he, het⟩ := hnear t
            exact (hg.1 t).congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) het
          · intro t ht
            obtain ⟨g, hg, he, _⟩ := hnear t
            obtain ⟨a, ha⟩ := hg.2 t ht
            exact ⟨a, ha.congr' (he.filter_mono nhdsWithin_le_nhds).symm⟩
        have hconstCadlag : CD (fun _ : ℝ≥0 => (1 : ℝ)) :=
          ⟨fun t => continuousWithinAt_const, fun t _ => ⟨1, tendsto_const_nhds⟩⟩
        have hlimAdm : ∀ᵐ ω ∂P, Admissible (one (fun _ : ℝ≥0 => (1 : ℝ))) :=
          Eventually.of_forall (fun _ i => hconstCadlag)
        have hprelimAdm : ∀ n, ∀ᵐ ω ∂P, Admissible (one (qbar q n ω)) := by
          intro n
          filter_upwards [ae_all_iff.mpr (q.fcfs n)] with ω hω
          intro i
          exact hqbarCadlag n ω hω
        have hinitProb : TendstoInMeasure P (fun n ω => q0bar q n ω) atTop (fun _ => 1) := by
          obtain ⟨S, mS, R, U, V, hR, hU, hV, hc⟩ := hinit.2.2
          letI : MeasurableSpace S := mS
          letI : IsProbabilityMeasure R := hR
          have hid (n : ℕ) : IdentDistrib (fun s => (U n s).1) (q0bar q n) R P := by
            simpa only [Function.comp_def, scalar] using (hU n).comp measurable_fst
          have hv : ∀ᵐ s ∂ R, (V s).1 = 1 := by
            have hd : IdentDistrib (fun s => (V s).1) (fun _ : Ω => (1 : ℝ)) R P := by
              simpa only [Function.comp_def, scalar] using hV.comp measurable_fst
            exact hd.symm.ae_snd (p := fun x => x = 1) (measurableSet_singleton 1) (Eventually.of_forall (fun _ => rfl))
          have ht : ∀ᵐ s ∂ R, Tendsto (fun n => (U n s).1) atTop (𝓝 1) := by
            filter_upwards [hc, hv] with s hs hv
            simpa only [hv] using hs.1
          have hm := tendstoInMeasure_of_tendsto_ae (fun n => (hid n).aestronglyMeasurable_fst) ht
          intro ε hε
          have he (n : ℕ) : R {s | ε ≤ edist (U n s).1 1} = P {s | ε ≤ edist (q0bar q n s) 1} :=
            (hid n).measure_mem_eq (measurableSet_le measurable_const (measurable_id.edist measurable_const))
          simpa only [← he] using hm ε hε
        have hcofinal (s : Set ℝ) : ∃ u : Set ℝ,
            u ⊆ s ∧ u.Countable ∧ ∀ x ∈ s, ∃ y ∈ u, x ≤ y := by
          by_cases hm : ∃ x ∈ s, ∀ y ∈ s, y ≤ x
          · obtain ⟨x, hx, hmax⟩ := hm
            exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.countable_singleton x,
              fun y hy => ⟨x, Set.mem_singleton x, hmax y hy⟩⟩
          · have hnext : ∀ x ∈ s, ∃ y ∈ s, x < y := by
              intro x hx
              by_contra! h
              exact hm ⟨x, hx, h⟩
            let D : Set ℚ := {r | ∃ y ∈ s, (r : ℝ) < y}
            choose f hf hlt using fun r : D => r.property
            refine ⟨Set.range f, ?_, Set.countable_range f, ?_⟩
            · rintro y ⟨r, rfl⟩
              exact hf r
            · intro x hx
              obtain ⟨y, hy, hxy⟩ := hnext x hx
              obtain ⟨r, hxr, hry⟩ := exists_rat_btwn hxy
              refine ⟨f ⟨r, y, hy, hry⟩, ⟨⟨r, y, hy, hry⟩, rfl⟩, ?_⟩
              exact (hxr.trans (hlt ⟨r, y, hy, hry⟩)).le
        have hcoinitial (s : Set ℝ) : ∃ u : Set ℝ,
            u ⊆ s ∧ u.Countable ∧ ∀ x ∈ s, ∃ y ∈ u, y ≤ x := by
          obtain ⟨v, hvs, hv, hco⟩ := hcofinal (Neg.neg '' s)
          refine ⟨Neg.neg '' v, ?_, hv.image _, ?_⟩
          · rintro y ⟨z, hz, rfl⟩
            obtain ⟨x, hx, hzx⟩ := hvs hz
            simpa only [← hzx, neg_neg] using hx
          · intro x hx
            obtain ⟨z, hz, hzx⟩ := hco (-x) ⟨x, hx, rfl⟩
            exact ⟨-z, ⟨z, hz, rfl⟩, by linarith⟩
        have hbracket (ν : Measure ℝ) [IsProbabilityMeasure ν] (s : Set ℝ)
            (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
            (hmass : ∀ r ∈ s, a ≤ ν.real (Set.Iic r) ∧ ν.real (Set.Iic r) ≤ b) :
            ∃ L U : Set ℝ, MeasurableSet L ∧ MeasurableSet U ∧ L ⊆ U ∧
              ν.real U - ν.real L ≤ b - a ∧
              ∀ r ∈ s, L ⊆ Set.Iic r ∧ Set.Iic r ⊆ U := by
          by_cases hs : s.Nonempty
          · obtain ⟨lo, hlo, hloc, hlower⟩ := hcoinitial s
            obtain ⟨hi, hhi, hhic, hupper⟩ := hcofinal s
            letI : Countable lo := hloc.to_subtype
            letI : Countable hi := hhic.to_subtype
            have hloNE : Nonempty lo := by
              obtain ⟨x, hx⟩ := hs
              obtain ⟨y, hy, _⟩ := hlower x hx
              exact ⟨⟨y, hy⟩⟩
            letI : Nonempty lo := hloNE
            let L : Set ℝ := ⋂ r : lo, Set.Iic (r : ℝ)
            let U : Set ℝ := ⋃ r : hi, Set.Iic (r : ℝ)
            have hLU (r : ℝ) (hr : r ∈ s) : L ⊆ Set.Iic r ∧ Set.Iic r ⊆ U := by
              obtain ⟨x, hx, hxr⟩ := hlower r hr
              obtain ⟨y, hy, hry⟩ := hupper r hr
              exact ⟨(Set.iInter_subset _ ⟨x, hx⟩).trans (Set.Iic_subset_Iic.mpr hxr),
                (Set.Iic_subset_Iic.mpr hry).trans (Set.subset_iUnion_of_subset ⟨y, hy⟩ subset_rfl)⟩
            have hU : ν U ≤ ENNReal.ofReal b := by
              have hd : Directed (· ⊆ ·) (fun r : hi => Set.Iic (r : ℝ)) := by
                intro x y
                rcases le_total (x : ℝ) y with h | h
                · exact ⟨y, Set.Iic_subset_Iic.mpr h, subset_rfl⟩
                · exact ⟨x, subset_rfl, Set.Iic_subset_Iic.mpr h⟩
              rw [show ν U = _ from hd.measure_iUnion]
              apply iSup_le
              intro r
              rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
              exact ENNReal.ofReal_le_ofReal (hmass r (hhi r.property)).2
            have hL : ENNReal.ofReal a ≤ ν L := by
              have hd : Directed (· ⊇ ·) (fun r : lo => Set.Iic (r : ℝ)) := by
                intro x y
                rcases le_total (x : ℝ) y with h | h
                · exact ⟨x, subset_rfl, Set.Iic_subset_Iic.mpr h⟩
                · exact ⟨y, Set.Iic_subset_Iic.mpr h, subset_rfl⟩
              rw [show ν L = _ from hd.measure_iInter
                (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨Classical.choice hloNE, measure_ne_top _ _⟩]
              apply le_iInf
              intro r
              rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
              exact ENNReal.ofReal_le_ofReal (hmass r (hlo r.property)).1
            have hUr : ν.real U ≤ b := by
              simpa only [measureReal_def, ENNReal.toReal_ofReal (ha.trans hab)] using
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hU
            have hLr : a ≤ ν.real L := by
              simpa only [measureReal_def, ENNReal.toReal_ofReal ha] using
                ENNReal.toReal_mono (measure_ne_top ν L) hL
            obtain ⟨r, hr⟩ := hs
            exact ⟨L, U, MeasurableSet.iInter fun _ => measurableSet_Iic,
              MeasurableSet.iUnion fun _ => measurableSet_Iic,
              (hLU r hr).1.trans (hLU r hr).2, by linarith, hLU⟩
          · refine ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, subset_rfl, ?_, ?_⟩
            · simp only [measureReal_empty, sub_self]
              linarith
            · intro r hr
              exact (hs ⟨r, hr⟩).elim
        have hfiniteBrackets (ν : Measure ℝ) [IsProbabilityMeasure ν] (M : ℕ) :
            ∃ L U : Fin (M + 2) → Set ℝ,
              (∀ k, MeasurableSet (L k)) ∧ (∀ k, MeasurableSet (U k)) ∧
              (∀ k, L k ⊆ U k) ∧
              (∀ k, ν.real (U k) - ν.real (L k) ≤ 1 / (M + 1 : ℕ)) ∧
              ∀ r : ℝ, ∃ k, L k ⊆ Set.Iic r ∧ Set.Iic r ⊆ U k := by
          have hd : (0 : ℝ) < (M + 1 : ℕ) := by positivity
          let S : Fin (M + 2) → Set ℝ := fun k =>
            {r | (k : ℕ) / ((M + 1 : ℕ) : ℝ) ≤ ν.real (Set.Iic r) ∧
              ν.real (Set.Iic r) ≤ ((k : ℕ) + 1 : ℝ) / (M + 1 : ℕ)}
          have hb (k : Fin (M + 2)) := hbracket ν (S k)
            ((k : ℕ) / ((M + 1 : ℕ) : ℝ)) (((k : ℕ) + 1 : ℝ) / (M + 1 : ℕ))
            (by positivity) (by apply div_le_div_of_nonneg_right _ hd.le; linarith)
            (fun _ hr => hr)
          choose L U hL hU hsub hgap hcover using hb
          refine ⟨L, U, hL, hU, hsub, ?_, ?_⟩
          · intro k
            convert hgap k using 1 <;> ring
          · intro r
            let j : ℕ := ⌊((M + 1 : ℕ) : ℝ) * ν.real (Set.Iic r)⌋₊
            have hj : j ≤ M + 1 := Nat.floor_le_of_le (by
              calc
                ((M + 1 : ℕ) : ℝ) * ν.real (Set.Iic r) ≤ ((M + 1 : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left measureReal_le_one hd.le
                _ = ((M + 1 : ℕ) : ℝ) := mul_one _)
            let k : Fin (M + 2) := ⟨j, by omega⟩
            apply Exists.intro k
            apply hcover k r
            constructor
            · apply (div_le_iff₀ hd).mpr
              simpa only [k, j, mul_comm] using
                (Nat.floor_le (a := ((M + 1 : ℕ) : ℝ) * ν.real (Set.Iic r)) (by positivity))
            · apply (le_div_iff₀ hd).mpr
              simpa only [k, j, mul_comm] using
                (Nat.lt_floor_add_one (((M + 1 : ℕ) : ℝ) * ν.real (Set.Iic r))).le
        have hsetsLLN (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ)
            (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
            (hd : ∀ i, Measure.map (X i) P = ν) (s : Set ℝ) (hs : MeasurableSet s) :
            ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
              (∑ i ∈ Finset.range n, s.indicator (fun _ => (1 : ℝ)) (X i ω)) / n)
              atTop (𝓝 (ν.real s)) := by
          let f : ℝ → ℝ := s.indicator (fun _ => 1)
          have hfm : Measurable f := measurable_const.indicator hs
          have hident (i : ℕ) : IdentDistrib (X i) id P ν :=
            ⟨(hm i).aemeasurable, measurable_id.aemeasurable, by simpa using hd i⟩
          have hi (i : ℕ) : IdentDistrib (fun ω => f (X i ω)) f P ν := by
            simpa only [Function.comp_def, id_eq] using (hident i).comp hfm
          have hint : Integrable (fun ω => f (X 0 ω)) P :=
            (hi 0).symm.integrable_snd ((integrable_const (1 : ℝ)).indicator hs)
          have hmean : (∫ ω, f (X 0 ω) ∂P) = ν.real s := by
            rw [(hi 0).integral_eq]
            exact integral_indicator_one hs
          have hh := strong_law_ae_real (fun i ω => f (X i ω)) hint
            (fun i j hij => (hind.indepFun hij).comp hfm hfm)
            (fun i => (hi i).trans (hi 0).symm)
          simpa only [hmean] using hh
        have hGC (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ)
            (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
            (hd : ∀ i, Measure.map (X i) P = ν) :
            ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ r : ℝ,
              |(∑ i ∈ Finset.range n, if X i ω ≤ r then (1 : ℝ) else 0) / n -
                ν.real (Set.Iic r)| < ε := by
          choose L U hL hU hsub hgap hcover using fun M => hfiniteBrackets ν M
          have hLL : ∀ M, ∀ k : Fin (M + 2), ∀ᵐ ω ∂P,
              Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
                (L M k).indicator (fun _ => (1 : ℝ)) (X i ω)) / n) atTop (𝓝 (ν.real (L M k))) :=
            fun M k => hsetsLLN ν X hm hind hd (L M k) (hL M k)
          have hUU : ∀ M, ∀ k : Fin (M + 2), ∀ᵐ ω ∂P,
              Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n,
                (U M k).indicator (fun _ => (1 : ℝ)) (X i ω)) / n) atTop (𝓝 (ν.real (U M k))) :=
            fun M k => hsetsLLN ν X hm hind hd (U M k) (hU M k)
          filter_upwards [ae_all_iff.mpr (fun M => ae_all_iff.mpr (hLL M)),
            ae_all_iff.mpr (fun M => ae_all_iff.mpr (hUU M))] with ω hωL hωU
          intro ε hε
          obtain ⟨M, hM⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 3 by positivity)
          have heL (k : Fin (M + 2)) : ∀ᶠ n : ℕ in atTop,
              |(∑ i ∈ Finset.range n, (L M k).indicator (fun _ => (1 : ℝ)) (X i ω)) / n -
                ν.real (L M k)| < ε / 3 := by
            simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hωL M k)) (ε / 3) (by positivity)
          have heU (k : Fin (M + 2)) : ∀ᶠ n : ℕ in atTop,
              |(∑ i ∈ Finset.range n, (U M k).indicator (fun _ => (1 : ℝ)) (X i ω)) / n -
                ν.real (U M k)| < ε / 3 := by
            simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hωU M k)) (ε / 3) (by positivity)
          filter_upwards [Filter.eventually_all.mpr heL, Filter.eventually_all.mpr heU] with n hnL hnU
          intro r
          obtain ⟨k, hkrL, hkrU⟩ := hcover M r
          have hmono {s t : Set ℝ} (hst : s ⊆ t) :
              (∑ i ∈ Finset.range n, s.indicator (fun _ => (1 : ℝ)) (X i ω)) / n ≤
              (∑ i ∈ Finset.range n, t.indicator (fun _ => (1 : ℝ)) (X i ω)) / n := by
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
            apply Finset.sum_le_sum
            intro i hi
            by_cases hxs : X i ω ∈ s
            · simp only [Set.indicator_of_mem hxs, Set.indicator_of_mem (hst hxs)]
              exact le_rfl
            · simp only [Set.indicator_of_notMem hxs]
              exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
          have hlow := hmono hkrL
          have hupp := hmono hkrU
          have hmassL := measureReal_mono hkrL (μ := ν)
          have hmassU := measureReal_mono hkrU (μ := ν)
          have hg := hgap M k
          have habL := abs_lt.mp (hnL k)
          have habU := abs_lt.mp (hnU k)
          simp only [Set.indicator_apply, Set.mem_Iic] at hlow hupp habL habU
          simp only [Nat.cast_add, Nat.cast_one] at hg
          apply abs_lt.mpr
          constructor <;> linarith
        have hGCprefix (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → ℝ)
            (hg : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ r : ℝ,
              |(∑ i ∈ Finset.range k, if X i ≤ r then (1 : ℝ) else 0) / k -
                ν.real (Set.Iic r)| < ε) :
            ∀ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
              ∀ k : ℕ, k ≤ c * (n + 1) → ∀ r : ℝ,
                |(∑ i ∈ Finset.range k, if X i ≤ r then (1 : ℝ) else 0) -
                  k * ν.real (Set.Iic r)| ≤ ε * (n + 1 : ℕ) := by
          intro c ε hε
          let δ : ℝ := ε / (c + 1 : ℕ)
          have hδ : 0 < δ := by dsimp [δ]; positivity
          obtain ⟨K, hK⟩ := eventually_atTop.mp (hg δ hδ)
          have hnatTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
          have hlarge : ∀ᶠ n : ℕ in atTop, (K : ℝ) ≤ ε * n :=
            (Tendsto.const_mul_atTop hε hnatTop).eventually_ge_atTop K
          filter_upwards [hlarge] with n hn
          intro k hk r
          let A : ℝ := ∑ i ∈ Finset.range k, if X i ≤ r then (1 : ℝ) else 0
          let F : ℝ := ν.real (Set.Iic r)
          have hF0 : 0 ≤ F := measureReal_nonneg
          have hF1 : F ≤ 1 := measureReal_le_one
          have hA0 : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
          have hA1 : A ≤ k := by
            calc
              A ≤ ∑ _i ∈ Finset.range k, (1 : ℝ) :=
                Finset.sum_le_sum (fun _ _ => by split_ifs <;> norm_num)
              _ = k := by simp
          change |A - k * F| ≤ ε * (n + 1 : ℕ)
          by_cases hkk : k < K
          · have hraw : |A - k * F| ≤ k := by
              apply abs_le.mpr
              constructor <;> nlinarith
            have hkK : (k : ℝ) ≤ K := by exact_mod_cast hkk.le
            have hn' : ε * (n : ℝ) ≤ ε * (n + 1 : ℕ) := by
              apply mul_le_mul_of_nonneg_left _ hε.le
              exact_mod_cast Nat.le_succ n
            exact hraw.trans (hkK.trans (hn.trans hn'))
          · by_cases hk0 : k = 0
            · simp only [hk0, A, Finset.sum_range_zero, Nat.cast_zero, zero_mul, sub_zero, abs_zero]
              positivity
            have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
            have hh := hK k (by omega) r
            change |A / k - F| < δ at hh
            have heq : A - (k : ℝ) * F = (k : ℝ) * (A / k - F) := by
              field_simp
            rw [heq, abs_mul, abs_of_pos hkpos]
            have hb : δ * (c : ℝ) ≤ ε := by
              have he : δ * ((c + 1 : ℕ) : ℝ) = ε := div_mul_cancel₀ ε (by positivity)
              simp only [Nat.cast_add, Nat.cast_one] at he
              nlinarith
            have hk' : (k : ℝ) ≤ (c : ℝ) * (n + 1 : ℕ) := by exact_mod_cast hk
            calc
              (k : ℝ) * |A / k - F| ≤ (k : ℝ) * δ := mul_le_mul_of_nonneg_left hh.le hkpos.le
              _ ≤ ((c : ℝ) * (n + 1 : ℕ)) * δ := mul_le_mul_of_nonneg_right hk' hδ.le
              _ ≤ ε * (n + 1 : ℕ) := by
                calc
                  (c : ℝ) * (n + 1 : ℕ) * δ = (δ * c) * (n + 1 : ℕ) := by ring
                  _ ≤ ε * (n + 1 : ℕ) := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
        have hblocks (F : ℝ → ℝ) (hFm : Monotone F) (hF0 : ∀ r, 0 ≤ F r)
            (hF1 : ∀ r, F r ≤ 1) (X r : ℕ → ℝ) (hr : Antitone r)
            (k B L : ℕ) (hk : k ≤ B * L) (e : ℝ)
            (hp : ∀ j, j ≤ k → ∀ s,
              |(∑ i ∈ Finset.range j, if X i ≤ s then (1 : ℝ) else 0) - j * F s| ≤ e) :
            |∑ i ∈ Finset.range k, ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i))| ≤
              2 * B * e + L := by
          have he : 0 ≤ e := by simpa only [Finset.sum_range_zero, Nat.cast_zero, zero_mul,
            sub_self, abs_zero] using hp 0 (Nat.zero_le k) 0
          have hinterval (l u : ℕ) (hlu : l ≤ u) (huk : u ≤ k) (hlen : u - l ≤ L) :
              |∑ i ∈ Finset.Ico l u, ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i))| ≤
                2 * e + L * (F (r l) - F (r u)) := by
            have hconst (s : ℝ) :
                |(∑ i ∈ Finset.Ico l u, if X i ≤ s then (1 : ℝ) else 0) -
                  (u - l : ℕ) * F s| ≤ 2 * e := by
              rw [Finset.sum_Ico_eq_sub _ hlu, Nat.cast_sub hlu]
              have hid : (∑ i ∈ Finset.range u, if X i ≤ s then (1 : ℝ) else 0) -
                  (∑ i ∈ Finset.range l, if X i ≤ s then (1 : ℝ) else 0) -
                  ((u : ℝ) - l) * F s =
                  ((∑ i ∈ Finset.range u, if X i ≤ s then (1 : ℝ) else 0) - u * F s) -
                  ((∑ i ∈ Finset.range l, if X i ≤ s then (1 : ℝ) else 0) - l * F s) := by ring
              rw [hid]
              rw [sub_eq_add_neg]
              exact (abs_add_le _ _).trans (by
                simpa only [abs_neg, two_mul] using add_le_add (hp u huk s) (hp l (hlu.trans huk) s))
            have hI (i : ℕ) (hi : i ∈ Finset.Ico l u) : r u ≤ r i ∧ r i ≤ r l :=
              ⟨hr (Finset.mem_Ico.mp hi).2.le, hr (Finset.mem_Ico.mp hi).1⟩
            have hrawL : (∑ i ∈ Finset.Ico l u, if X i ≤ r u then (1 : ℝ) else 0) ≤
                ∑ i ∈ Finset.Ico l u, if X i ≤ r i then (1 : ℝ) else 0 := by
              apply Finset.sum_le_sum
              intro i hi
              by_cases h : X i ≤ r u
              · simp [h, h.trans (hI i hi).1]
              · simp only [if_neg h]
                split_ifs <;> norm_num
            have hrawU : (∑ i ∈ Finset.Ico l u, if X i ≤ r i then (1 : ℝ) else 0) ≤
                ∑ i ∈ Finset.Ico l u, if X i ≤ r l then (1 : ℝ) else 0 := by
              apply Finset.sum_le_sum
              intro i hi
              by_cases h : X i ≤ r i
              · simp [h, h.trans (hI i hi).2]
              · simp only [if_neg h]
                split_ifs <;> norm_num
            have hmassL : (u - l : ℕ) * F (r u) ≤ ∑ i ∈ Finset.Ico l u, F (r i) := by
              simpa using Finset.sum_le_sum (s := Finset.Ico l u)
                (f := fun _ => F (r u)) (g := fun i => F (r i)) (fun i hi => hFm (hI i hi).1)
            have hmassU : (∑ i ∈ Finset.Ico l u, F (r i)) ≤ (u - l : ℕ) * F (r l) := by
              simpa using Finset.sum_le_sum (s := Finset.Ico l u)
                (f := fun i => F (r i)) (g := fun _ => F (r l)) (fun i hi => hFm (hI i hi).2)
            have hdiff : 0 ≤ F (r l) - F (r u) := sub_nonneg.mpr (hFm (hr hlu))
            have hlen' : ((u - l : ℕ) : ℝ) ≤ L := by exact_mod_cast hlen
            have hprod := mul_le_mul_of_nonneg_right hlen' hdiff
            have hcL := abs_le.mp (hconst (r u))
            have hcU := abs_le.mp (hconst (r l))
            rw [Finset.sum_sub_distrib]
            apply abs_le.mpr
            constructor <;> nlinarith only [hrawL, hrawU, hmassL, hmassU, hprod, hcL.1, hcL.2, hcU.1, hcU.2]
          have hpartial : ∀ j : ℕ,
              |∑ i ∈ Finset.range (min k (j * L)),
                ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i))| ≤
                2 * j * e + L * (F (r 0) - F (r (min k (j * L)))) := by
            intro j
            induction j with
            | zero => simp
            | succ j ih =>
              let l := min k (j * L)
              let u := min k ((j + 1) * L)
              have hlu : l ≤ u := min_le_min le_rfl (Nat.mul_le_mul_right L (Nat.le_succ j))
              have huk : u ≤ k := Nat.min_le_left _ _
              have hlen : u - l ≤ L := by dsimp [l, u]; rw [Nat.add_mul]; omega
              have hsum : (∑ i ∈ Finset.range u,
                  ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i))) =
                  (∑ i ∈ Finset.range l, ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i))) +
                  ∑ i ∈ Finset.Ico l u, ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i)) := by
                rw [Finset.sum_Ico_eq_sub _ hlu]
                ring
              change |∑ i ∈ Finset.range u, _| ≤ 2 * (j + 1 : ℕ) * e + _
              rw [hsum]
              have hstep := hinterval l u hlu huk hlen
              have htri := abs_add_le
                (∑ i ∈ Finset.range l, ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i)))
                (∑ i ∈ Finset.Ico l u, ((if X i ≤ r i then (1 : ℝ) else 0) - F (r i)))
              simp only [Nat.cast_add, Nat.cast_one] at *
              dsimp only [l] at htri hstep
              nlinarith only [htri, ih, hstep]
          have hh := hpartial B
          rw [Nat.min_eq_left hk] at hh
          have hb : F (r 0) - F (r k) ≤ 1 := by linarith [hF1 (r 0), hF0 (r k)]
          have hp' := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
          nlinarith only [hh, hp']
        have hreadyMono (p : SamplePath) : Monotone (ready p) := by
          intro j k hjk
          simp only [ready]
          split_ifs with hj hk
          · exact le_rfl
          · simpa only [p.τ_zero] using p.τ_mono (Nat.zero_le (k + 1 - (p.Q₀ - p.N)))
          · omega
          · exact p.τ_mono (Nat.sub_le_sub_right (Nat.add_le_add_right hjk 1) _)
        have hentryMono (p : SamplePath) (hp : IsFCFS p) : Monotone (entry p) := by
          obtain ⟨_, _, hf, _, s, a, _, hmin, he, hu⟩ := hp
          apply monotone_nat_of_le_succ
          intro j
          rw [he, he]
          apply max_le_max (hreadyMono p (Nat.le_succ j))
          rw [hu]
          split_ifs with h
          · have hh := le_max_right (ready p j) (a j (s j))
            rw [← he] at hh
            linarith [hf (j + 1)]
          · exact hmin j _
        have htailCDF (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
            G ν t = 1 - ν.real (Set.Iic t) := by
          change ν.real (Set.Ioi t) = 1 - ν.real (Set.Iic t)
          simpa only [Set.compl_Iic] using probReal_compl_eq_one_sub (μ := ν) (s := Set.Iic t) measurableSet_Iic
        have hsumShift (f : ℕ → ℝ) (k : ℕ) :
            (∑ i ∈ Finset.Icc 1 k, f i) = ∑ j ∈ Finset.range k, f (j + 1) := by
          have he : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
            ext i
            simp only [Finset.mem_Icc, Finset.mem_Ico]
            omega
          rw [he, Finset.sum_Ico_eq_sum_range]
          simp [Nat.add_comm]
        have hm2Prefix (p : SamplePath) (t : ℝ) :
            M2 μ p t =
              -∑ j ∈ Finset.range (p.Q₀ - p.N + p.A t),
                ((if p.η (j + 1) ≤ t - entry p j then (1 : ℝ) else 0) -
                  μ.real (Set.Iic (t - entry p j))) := by
          letI : IsProbabilityMeasure μ := q.service_law.1
          unfold M2
          rw [hsumShift, hsumShift, Finset.sum_range_add]
          simp only [Finset.sum_add_distrib, neg_add_rev]
          have hfirst : (∑ j ∈ Finset.range (p.Q₀ - p.N),
              ((if t < p.wt (j + 1) + p.η (j + 1) then (1 : ℝ) else 0) -
                G μ (t - p.wt (j + 1)))) =
              -∑ j ∈ Finset.range (p.Q₀ - p.N),
                ((if p.η (j + 1) ≤ t - entry p j then (1 : ℝ) else 0) -
                  μ.real (Set.Iic (t - entry p j))) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            rw [entry, if_pos (Finset.mem_range.mp hj), htailCDF]
            by_cases h : t < p.wt (j + 1) + p.η (j + 1)
            · have hh : ¬p.η (j + 1) ≤ t - p.wt (j + 1) := by linarith
              simp [h, hh]
            · have hh : p.η (j + 1) ≤ t - p.wt (j + 1) := by linarith
              simp [h, hh]
          have hsecond : (∑ j ∈ Finset.range (p.A t),
              ((if t < p.τ (j + 1) + p.w (j + 1) + p.η (p.Q₀ - p.N + (j + 1)) then (1 : ℝ) else 0) -
                G μ (t - p.τ (j + 1) - p.w (j + 1)))) =
              -∑ j ∈ Finset.range (p.A t),
                ((if p.η (p.Q₀ - p.N + j + 1) ≤ t - entry p (p.Q₀ - p.N + j) then (1 : ℝ) else 0) -
                  μ.real (Set.Iic (t - entry p (p.Q₀ - p.N + j)))) := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            have hj' : ¬p.Q₀ - p.N + j < p.Q₀ - p.N := by omega
            have hidx : p.Q₀ - p.N + j + 1 - (p.Q₀ - p.N) = j + 1 := by omega
            rw [entry, if_neg hj', hidx, htailCDF]
            rw [show t - (p.τ (j + 1) + p.w (j + 1)) = t - p.τ (j + 1) - p.w (j + 1) by ring]
            rw [Nat.add_assoc]
            by_cases h : t < p.τ (j + 1) + p.w (j + 1) + p.η (p.Q₀ - p.N + (j + 1))
            · have hh : ¬p.η (p.Q₀ - p.N + (j + 1)) ≤ t - p.τ (j + 1) - p.w (j + 1) := by linarith
              simp [h, hh]
            · have hh : p.η (p.Q₀ - p.N + (j + 1)) ≤ t - p.τ (j + 1) - p.w (j + 1) := by linarith
              simp [h, hh]
          rw [hfirst, hsecond]
          ring
        have hnonnegService : ∀ᵐ s ∂μ, (0 : ℝ) ≤ s := by
          rw [ae_iff]
          rw [show {x : ℝ | ¬0 ≤ x} = Set.Iio 0 by ext x; simp]
          exact q.service_law.2.1
        have hwaitIntegral (t a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
            (∫ s in Set.Icc 0 t, if a ≤ t - s ∧ t - s < b then (1 : ℝ) else 0 ∂μ) =
              G μ (t - b) - G μ (t - a) := by
          have hsetInt : (∫ s in Set.Icc 0 t,
              if a ≤ t - s ∧ t - s < b then (1 : ℝ) else 0 ∂μ) = μ.real (Set.Ioc (t - b) (t - a)) := by
            rw [← integral_indicator measurableSet_Icc]
            rw [← integral_indicator_one (μ := μ) (s := Set.Ioc (t - b) (t - a)) measurableSet_Ioc]
            apply integral_congr_ae
            filter_upwards [hnonnegService] with s hs
            by_cases h : s ∈ Set.Ioc (t - b) (t - a)
            · have hsT : s ∈ Set.Icc (0 : ℝ) t := ⟨hs, by have := h.2; linarith⟩
              have hcond : a ≤ t - s ∧ t - s < b := by
                constructor <;> obtain ⟨h1, h2⟩ := h <;> linarith
              simp only [Set.indicator_of_mem hsT, Set.indicator_of_mem h, if_pos hcond, Pi.one_apply]
            · by_cases hsT : s ∈ Set.Icc (0 : ℝ) t
              · have hcond : ¬(a ≤ t - s ∧ t - s < b) := by
                  intro hc
                  exact h ⟨by linarith [hc.2], by linarith [hc.1]⟩
                simp only [Set.indicator_of_mem hsT, Set.indicator_of_notMem h, if_neg hcond]
              · simp only [Set.indicator_of_notMem hsT, Set.indicator_of_notMem h]
          rw [hsetInt]
          change μ.real (Set.Ioc (t - b) (t - a)) = μ.real (Set.Ioi (t - b)) - μ.real (Set.Ioi (t - a))
          rw [← Set.Ioi_sdiff_Ioi]
          exact measureReal_sdiff (fun s hs => by
            change t - a < s at hs
            change t - b < s
            linarith) measurableSet_Ioi
        have hwaitIntegrable (t a b : ℝ) :
            Integrable (fun s : ℝ => if a ≤ t - s ∧ t - s < b then (1 : ℝ) else 0)
              (μ.restrict (Set.Icc 0 t)) := by
          have hs : MeasurableSet {s : ℝ | a ≤ t - s ∧ t - s < b} :=
            (measurableSet_le measurable_const (measurable_const.sub measurable_id)).inter
              (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
          have heq : (fun s : ℝ => if a ≤ t - s ∧ t - s < b then (1 : ℝ) else 0) =
              {s : ℝ | a ≤ t - s ∧ t - s < b}.indicator (fun _ => (1 : ℝ)) := by
            funext s
            simp only [Set.indicator_apply, Set.mem_setOf_eq]
          rw [heq]
          exact (integrable_const (μ := μ.restrict (Set.Icc 0 t)) (1 : ℝ)).indicator hs
        have hwaitFixed (p : SamplePath) (hp : NonIdling p)
            (t s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) t) :
            max ((Q p (t - s) : ℝ) - p.N) 0 =
              (∑ i ∈ Finset.Icc 1 (p.Q₀ - p.N),
                if 0 ≤ t - s ∧ t - s < p.wt i then (1 : ℝ) else 0) +
              ∑ i ∈ Finset.Icc 1 (p.A t),
                if p.τ i ≤ t - s ∧ t - s < p.τ i + p.w i then (1 : ℝ) else 0 := by
          have hts : 0 ≤ t - s := by linarith [hs.2]
          rw [hp (t - s) hts]
          simp only [hts, true_and]
          congr 1
          have hle : p.A (t - s) ≤ p.A t := by
            by_cases h0 : p.A (t - s) = 0
            · simp [h0]
            · have hpos : 1 ≤ p.A (t - s) := by omega
              exact (hcount p t _ hpos).mp
                (((hcount p (t - s) _ hpos).mpr le_rfl).trans (by linarith [hs.1]))
          apply Finset.sum_subset
          · intro i hi
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
            exact Finset.mem_Icc.mpr ⟨hi1, hi2.trans hle⟩
          · intro i hi hnot
            obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
            have hτ : ¬p.τ i ≤ t - s := by
              intro h
              exact hnot (Finset.mem_Icc.mpr ⟨hi1, (hcount p (t - s) i hi1).mp h⟩)
            simp [hτ]
        have hsystem (p : SamplePath) (hp : NonIdling p)
            (t : ℝ) (ht : 0 ≤ t) :
            (Q p t : ℝ) = I μ μ₀ p t +
              W0 μ₀ p t + M2 μ p t +
              AG μ p t +
              ∫ s in Set.Icc 0 t, max ((Q p (t - s) : ℝ) - p.N) 0 ∂μ := by
          have hint₁ (i : ℕ) := hwaitIntegrable t 0 (p.wt i)
          have hint₂ (i : ℕ) := hwaitIntegrable t (p.τ i) (p.τ i + p.w i)
          have hInt : (∫ s in Set.Icc 0 t, max ((Q p (t - s) : ℝ) - p.N) 0 ∂μ) =
              (∑ i ∈ Finset.Icc 1 (p.Q₀ - p.N),
                (G μ (t - p.wt i) - G μ t)) +
              ∑ i ∈ Finset.Icc 1 (p.A t),
                (G μ (t - p.τ i - p.w i) - G μ (t - p.τ i)) := by
            calc
              _ = ∫ s in Set.Icc 0 t,
                  (∑ i ∈ Finset.Icc 1 (p.Q₀ - p.N),
                    if 0 ≤ t - s ∧ t - s < p.wt i then (1 : ℝ) else 0) +
                  ∑ i ∈ Finset.Icc 1 (p.A t),
                    if p.τ i ≤ t - s ∧ t - s < p.τ i + p.w i then (1 : ℝ) else 0 ∂μ := by
                apply setIntegral_congr_fun measurableSet_Icc
                intro s hs
                exact hwaitFixed p hp t s hs
              _ = (∑ i ∈ Finset.Icc 1 (p.Q₀ - p.N),
                  ∫ s in Set.Icc 0 t, if 0 ≤ t - s ∧ t - s < p.wt i then (1 : ℝ) else 0 ∂μ) +
                  ∑ i ∈ Finset.Icc 1 (p.A t),
                  ∫ s in Set.Icc 0 t, if p.τ i ≤ t - s ∧ t - s < p.τ i + p.w i then (1 : ℝ) else 0 ∂μ := by
                rw [integral_add (integrable_finset_sum _ (fun i _ => hint₁ i))
                  (integrable_finset_sum _ (fun i _ => hint₂ i)),
                  integral_finset_sum _ (fun i _ => hint₁ i), integral_finset_sum _ (fun i _ => hint₂ i)]
              _ = _ := by
                congr 1
                · apply Finset.sum_congr rfl
                  intro i hi
                  simpa only [sub_zero] using hwaitIntegral t 0 (p.wt i) le_rfl (p.wt_nonneg i)
                · apply Finset.sum_congr rfl
                  intro i hi
                  have hτ : 0 ≤ p.τ i := by simpa only [p.τ_zero] using p.τ_mono (Nat.zero_le i)
                  simpa only [sub_add_eq_sub_sub] using
                    hwaitIntegral t (p.τ i) (p.τ i + p.w i) hτ (by linarith [p.w_nonneg i])
          rw [hInt]
          simp only [Q, I, W0,
            M2, AG, Nat.cast_add, ← Finset.sum_boole,
            Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
          ring
        have hAcount (p : SamplePath) (r t : ℝ) (hrt : r ≤ t) :
            (p.A r : ℝ) = ∑ i ∈ Finset.Icc 1 (p.A t), if p.τ i ≤ r then (1 : ℝ) else 0 := by
          have hfilter : (Finset.Icc 1 (p.A t)).filter (fun i => p.τ i ≤ r) = Finset.Icc 1 (p.A r) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hi, _⟩, hit⟩
              exact ⟨hi, (hcount p r i hi).mp hit⟩
            · rintro ⟨hi, hir⟩
              have hit := (hcount p r i hi).mpr hir
              exact ⟨⟨hi, (hcount p t i hi).mp (hit.trans hrt)⟩, hit⟩
          rw [Finset.sum_boole, hfilter]
          simp
        have hAG (p : SamplePath) (t : ℝ) :
            AG μ p t = (p.A t : ℝ) * G μ 0 -
              ∫ s in Set.Ioc (0 : ℝ) t, (p.A (t - s) : ℝ) ∂μ := by
          have hInt (i : ℕ) (hi : i ∈ Finset.Icc 1 (p.A t)) :
              (∫ s in Set.Ioc (0 : ℝ) t, if p.τ i ≤ t - s then (1 : ℝ) else 0 ∂μ) =
                G μ 0 - G μ (t - p.τ i) := by
            have hτ0 : 0 ≤ p.τ i := by simpa only [p.τ_zero] using p.τ_mono (Nat.zero_le i)
            have hτt : p.τ i ≤ t := (hcount p t i (Finset.mem_Icc.mp hi).1).mpr (Finset.mem_Icc.mp hi).2
            have hmeas : MeasurableSet {s : ℝ | p.τ i ≤ t - s} :=
              measurableSet_le measurable_const (measurable_const.sub measurable_id)
            change (∫ s in Set.Ioc (0 : ℝ) t,
              ({s : ℝ | p.τ i ≤ t - s}.indicator (fun _ => (1 : ℝ))) s ∂μ) = _
            rw [setIntegral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
            have he : {s : ℝ | p.τ i ≤ t - s} ∩ Set.Ioc 0 t = Set.Ioc 0 (t - p.τ i) := by
              ext s
              simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Ioc]
              constructor
              · rintro ⟨h, h0, ht⟩
                exact ⟨h0, by linarith⟩
              · rintro ⟨h0, ht⟩
                exact ⟨by linarith, h0, by linarith⟩
            rw [Set.inter_comm, he]
            change μ.real (Set.Ioc 0 (t - p.τ i)) = μ.real (Set.Ioi 0) - μ.real (Set.Ioi (t - p.τ i))
            rw [← Set.Ioi_sdiff_Ioi]
            exact measureReal_sdiff (fun s hs => by
              change t - p.τ i < s at hs
              change 0 < s
              linarith) measurableSet_Ioi
          have hint (i : ℕ) : Integrable (fun s : ℝ => if p.τ i ≤ t - s then (1 : ℝ) else 0)
              (μ.restrict (Set.Ioc 0 t)) := by
            have hmeas : MeasurableSet {s : ℝ | p.τ i ≤ t - s} :=
              measurableSet_le measurable_const (measurable_const.sub measurable_id)
            change Integrable ({s : ℝ | p.τ i ≤ t - s}.indicator (fun _ => (1 : ℝ))) _
            exact (integrable_const (μ := μ.restrict (Set.Ioc 0 t)) (1 : ℝ)).indicator hmeas
          have hcalc : (∫ s in Set.Ioc (0 : ℝ) t, (p.A (t - s) : ℝ) ∂μ) =
              (p.A t : ℝ) * G μ 0 - AG μ p t := by
            calc
              _ = ∫ s in Set.Ioc (0 : ℝ) t,
                  ∑ i ∈ Finset.Icc 1 (p.A t), if p.τ i ≤ t - s then (1 : ℝ) else 0 ∂μ := by
                apply setIntegral_congr_fun measurableSet_Ioc
                intro s hs
                exact hAcount p _ t (by linarith [hs.1])
              _ = ∑ i ∈ Finset.Icc 1 (p.A t),
                  (G μ 0 - G μ (t - p.τ i)) := by
                rw [integral_finset_sum _ (fun i _ => hint i)]
                exact Finset.sum_congr rfl (fun i hi => hInt i hi)
              _ = _ := by simp [Finset.sum_sub_distrib, AG]
          linarith
        have hFeIntegral (t : ℝ) (ht : 0 ≤ t) :
            Fe μ t = t * G μ 0 - ∫ s in Set.Ioc (0 : ℝ) t, t - s ∂μ := by
          have hminInt : Integrable (fun x : ℝ => min x t) μ := by
            apply Integrable.of_bound (measurable_id.min measurable_const).aestronglyMeasurable t
            filter_upwards [hnonnegService] with x hx
            change ‖min x t‖ ≤ t
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx ht)]
            exact min_le_right _ _
          have hmin0 : 0 ≤ᵐ[μ] (fun x : ℝ => min x t) := by
            filter_upwards [hnonnegService] with x hx
            exact le_min hx ht
          have hminT : (fun x : ℝ => min x t) ≤ᵐ[μ] (fun _ => t) :=
            Eventually.of_forall (fun _ => min_le_right _ _)
          have hFeMin : Fe μ t = ∫ x : ℝ, min x t ∂μ := by
            have hh := hminInt.integral_eq_integral_Ioc_meas_le hmin0 hminT
            unfold Fe tail
            rw [integral_Icc_eq_integral_Ioc, hh]
            have hae := meas_le_ae_eq_meas_lt μ (volume.restrict (Set.Ioc (0 : ℝ) t)) (id : ℝ → ℝ)
            apply integral_congr_ae
            filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with u hu hut
            have hs : {x : ℝ | u ≤ min x t} = {x : ℝ | u ≤ x} := by
              ext x
              simp only [Set.mem_setOf_eq, le_min_iff]
              exact and_iff_left hut.2
            rw [hs, measureReal_def]
            change (μ {x : ℝ | u < x}).toReal = (μ {x : ℝ | u ≤ x}).toReal
            exact congrArg ENNReal.toReal hu.symm
          have hi₁ : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun _ => t)) μ :=
            (integrable_const t).indicator measurableSet_Ioi
          have hi₂ : Integrable ((Set.Ioc (0 : ℝ) t).indicator (fun s => t - s)) μ :=
            ((integrable_const t).sub q.service_law.2.2.1).indicator measurableSet_Ioc
          have he : (fun x : ℝ => min x t) =ᵐ[μ]
              (fun x => (Set.Ioi (0 : ℝ)).indicator (fun _ => t) x -
                (Set.Ioc (0 : ℝ) t).indicator (fun s => t - s) x) := by
            filter_upwards [hnonnegService] with x hx
            by_cases hx0 : 0 < x
            · by_cases hxt : x ≤ t
              · simp only [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx0), Set.indicator_of_mem (show x ∈ Set.Ioc 0 t from ⟨hx0, hxt⟩),
                  min_eq_left hxt]
                ring
              · simp only [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx0),
                  Set.indicator_of_notMem (show x ∉ Set.Ioc 0 t from fun h => hxt h.2),
                  min_eq_right (le_of_not_ge hxt), sub_zero]
            · have hxz : x = 0 := by linarith
              simp [hxz, ht]
          rw [hFeMin, integral_congr_ae he, integral_sub hi₁ hi₂,
            integral_indicator_const t measurableSet_Ioi, integral_indicator measurableSet_Ioc]
          change μ.real (Set.Ioi 0) • t - _ = t * G μ 0 - _
          simp only [smul_eq_mul, G, measureReal_def, mul_comm]
        have hExpInt : Integrable (fun s : ℝ => Real.exp (-s)) μ := by
          apply Integrable.of_bound (by fun_prop) 1
          filter_upwards [hnonnegService] with s hs
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by linarith)
        let R : ℝ := ∫ s : ℝ, Real.exp (-s) ∂μ
        have hR0 : 0 ≤ R := integral_nonneg (fun _ => (Real.exp_pos _).le)
        have hR1 : R < 1 := by
          have hpos : μ (Set.Ioi (0 : ℝ)) ≠ 0 := by
            intro hzero
            have hae : ∀ᵐ s ∂μ, s ≤ (0 : ℝ) := by
              rw [ae_iff]
              rw [show {a : ℝ | ¬a ≤ 0} = Set.Ioi 0 by ext x; simp]
              exact hzero
            have hid0 : (id : ℝ → ℝ) =ᵐ[μ] 0 := by
              filter_upwards [hnonnegService, hae] with s hs hs'
              exact le_antisymm hs' hs
            have hh := integral_eq_zero_of_ae hid0
            change (∫ x : ℝ, x ∂μ) = 0 at hh
            rw [q.service_law.2.2.2] at hh
            norm_num at hh
          have hnn : 0 ≤ᵐ[μ] (fun s : ℝ => 1 - Real.exp (-s)) := by
            filter_upwards [hnonnegService] with s hs
            exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
          have hsupport : Set.Ioi (0 : ℝ) ⊆ Function.support (fun s : ℝ => 1 - Real.exp (-s)) := by
            intro s hs
            change 1 - Real.exp (-s) ≠ 0
            have hh : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith [show 0 < s from hs])
            linarith
          have hspos : 0 < μ (Function.support (fun s : ℝ => 1 - Real.exp (-s))) :=
            (pos_iff_ne_zero.mpr hpos).trans_le (measure_mono hsupport)
          have hh := (integral_pos_iff_support_of_nonneg_ae hnn ((integrable_const 1).sub hExpInt)).mpr hspos
          rw [integral_sub (integrable_const 1) hExpInt] at hh
          simpa [R] using hh
        have hweighted (f : ℝ → ℝ) (T C ε : ℝ) (hT : 0 ≤ T) (hC : 0 ≤ C) (hε : 0 ≤ ε)
            (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, |f t| ≤ C)
            (hint : ∀ t ∈ Set.Icc (0 : ℝ) T,
              Integrable (fun s : ℝ => max (f (t - s) - 1) 0) (μ.restrict (Set.Icc 0 t)))
            (hdriver : ∀ t ∈ Set.Icc (0 : ℝ) T,
              |f t - 1 - ∫ s in Set.Icc 0 t, max (f (t - s) - 1) 0 ∂μ| ≤ ε) :
            ∀ t ∈ Set.Icc (0 : ℝ) T, |f t - 1| ≤ (Real.exp T / (1 - R)) * ε := by
          let E : ℝ → ℝ := fun t => max (f t - 1) 0
          let S : Set ℝ := (fun t => Real.exp (-t) * E t) '' Set.Icc 0 T
          have hS : S.Nonempty := ⟨Real.exp 0 * E 0, 0, ⟨le_rfl, hT⟩, by simp⟩
          have hEb (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : E t ≤ C + 1 := by
            have hh := (abs_le.mp (hf t ht)).2
            exact max_le (by linarith) (by linarith)
          have hSb : BddAbove S := by
            refine ⟨C + 1, ?_⟩
            rintro y ⟨t, ht, rfl⟩
            have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
            calc
              Real.exp (-t) * E t ≤ 1 * E t := mul_le_mul_of_nonneg_right he (le_max_right _ _)
              _ ≤ C + 1 := by simpa using hEb t ht
          let M : ℝ := sSup S
          have hMt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) : Real.exp (-t) * E t ≤ M :=
            le_csSup hSb ⟨t, ht, rfl⟩
          have hM0 : 0 ≤ M := (mul_nonneg (Real.exp_pos _).le (le_max_right _ _)).trans (hMt 0 ⟨le_rfl, hT⟩)
          have hInt (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
              Real.exp (-t) * (∫ s in Set.Icc 0 t, E (t - s) ∂μ) ≤ M * R := by
            rw [← integral_const_mul]
            calc
              _ ≤ ∫ s in Set.Icc 0 t, M * Real.exp (-s) ∂μ := by
                apply integral_mono_ae ((hint t ht).const_mul _) ((hExpInt.const_mul M).restrict)
                filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
                have hts : t - s ∈ Set.Icc (0 : ℝ) T := ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩
                have he : Real.exp (-t) = Real.exp (-s) * Real.exp (-(t - s)) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
                rw [he]
                calc
                  Real.exp (-s) * Real.exp (-(t - s)) * E (t - s) =
                      Real.exp (-s) * (Real.exp (-(t - s)) * E (t - s)) := mul_assoc _ _ _
                  _ ≤ Real.exp (-s) * M := mul_le_mul_of_nonneg_left (hMt _ hts) (Real.exp_pos _).le
                  _ = M * Real.exp (-s) := mul_comm _ _
              _ ≤ ∫ s, M * Real.exp (-s) ∂μ :=
                setIntegral_le_integral (hExpInt.const_mul M) (Eventually.of_forall (fun _ => mul_nonneg hM0 (Real.exp_pos _).le))
              _ = M * R := integral_const_mul _ _
          have hpoint (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
              Real.exp (-t) * |f t - 1| ≤ ε + M * R := by
            let I : ℝ := ∫ s in Set.Icc 0 t, E (t - s) ∂μ
            have hI0 : 0 ≤ I := integral_nonneg (fun _ => le_max_right _ _)
            have hd := hdriver t ht
            change |f t - 1 - I| ≤ ε at hd
            have ha : |f t - 1| ≤ ε + I := by
              calc
                |f t - 1| = |(f t - 1 - I) + I| := by congr 1; ring
                _ ≤ |f t - 1 - I| + |I| := abs_add_le _ _
                _ ≤ ε + I := by rwa [abs_of_nonneg hI0, add_le_add_iff_right]
            have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
            have hh := mul_le_mul_of_nonneg_left ha (Real.exp_pos (-t)).le
            have hεe := mul_le_mul_of_nonneg_right he hε
            have hi := hInt t ht
            change Real.exp (-t) * I ≤ M * R at hi
            nlinarith only [hh, hεe, hi]
          have hMs : M ≤ ε + M * R := by
            apply csSup_le hS
            rintro y ⟨t, ht, rfl⟩
            have hEabs : E t ≤ |f t - 1| := max_le (le_abs_self _) (abs_nonneg _)
            exact (mul_le_mul_of_nonneg_left hEabs (Real.exp_pos _).le).trans (hpoint t ht)
          have hdR : 0 < 1 - R := sub_pos.mpr hR1
          have hMb : M ≤ ε / (1 - R) := (le_div_iff₀ hdR).mpr (by nlinarith only [hMs])
          have hbound : ε + M * R ≤ ε / (1 - R) := by
            have hh := mul_le_mul_of_nonneg_right hMb hR0
            have he : ε + (ε / (1 - R)) * R = ε / (1 - R) := by field_simp; ring
            linarith only [hh, he]
          intro t ht
          have hh := (hpoint t ht).trans hbound
          calc
            |f t - 1| = Real.exp t * (Real.exp (-t) * |f t - 1|) := by
              rw [← mul_assoc, ← Real.exp_add]
              simp
            _ ≤ Real.exp t * (ε / (1 - R)) := mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
            _ ≤ Real.exp T * (ε / (1 - R)) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2) (div_nonneg hε hdR.le)
            _ = (Real.exp T / (1 - R)) * ε := by ring
        have hcadlagBound (f : RPath) (hf : CD f) (T : ℝ≥0) :
            ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ≥0) T, |f t| ≤ C := by
          have hlocal (t : ℝ≥0) : ∃ C : ℝ, ∀ᶠ s in 𝓝 t, |f s| ≤ C := by
            have hleft : ∃ a : ℝ, Tendsto f (𝓝[<] t) (𝓝 a) := by
              by_cases ht : t = 0
              · subst t
                refine ⟨0, ?_⟩
                have he : Set.Iio (0 : ℝ≥0) = ∅ := by ext x; simp
                simp only [he, nhdsWithin_empty]
                exact tendsto_bot
              · exact hf.2 t (pos_iff_ne_zero.mpr ht)
            obtain ⟨a, ha⟩ := hleft
            have hright := ((hf.1 t).abs).eventually_lt_const (lt_add_one |f t|)
            have hleft' := ha.abs.eventually_lt_const (lt_add_one |a|)
            refine ⟨|f t| + |a| + 2, ?_⟩
            have hnhds : 𝓝 t = 𝓝[Set.Ici t] t ⊔ 𝓝[Set.Iio t] t := by
              rw [← nhdsWithin_union]
              have hs : Set.Ici t ∪ Set.Iio t = Set.univ := by
                ext s
                simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iio, Set.mem_univ, iff_true]
                exact le_or_gt t s
              rw [hs, nhdsWithin_univ]
            rw [hnhds, eventually_sup]
            constructor
            · filter_upwards [hright] with s hs
              linarith [abs_nonneg a]
            · filter_upwards [hleft'] with s hs
              linarith [abs_nonneg (f t)]
          choose C hC using hlocal
          choose U hU hUopen htU using fun t => mem_nhds_iff.mp (hC t)
          obtain ⟨I, hI⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) T)).elim_finite_subcover
            U hUopen (fun t _ => Set.mem_iUnion.mpr ⟨t, htU t⟩)
          refine ⟨∑ t ∈ I, max (C t) 0, Finset.sum_nonneg (fun _ _ => le_max_right _ _), ?_⟩
          intro t ht
          obtain ⟨u, hu, htu⟩ := Set.mem_iUnion₂.mp (hI ht)
          exact ((hU u htu).trans (le_max_left _ _)).trans
            (Finset.single_le_sum (fun _ _ => le_max_right _ _) hu)
        have hSkBound (xs : ℕ → RPath) (x : RPath)
            (hs : KurtzProtter91.Integrals.SkorohodTendsto xs x) (t : ℝ≥0) :
            ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |xs n t| ≤ C := by
          obtain ⟨_, hx, l, hl, hv, ht⟩ := hs
          let T : ℝ≥0 := t + 1
          obtain ⟨C, hC0, hC⟩ := hcadlagBound x hx T
          have hT : t < T := by dsimp [T]; exact lt_add_one t
          have htime : ∀ᶠ n : ℕ in atTop, t < l n T :=
            ((ht T).tendsto_at ⟨by positivity, le_rfl⟩).eventually_const_lt hT
          have hval := (Metric.tendstoUniformlyOn_iff.mp (hv T)) 1 (by norm_num)
          refine ⟨C + 1, ?_⟩
          filter_upwards [htime, hval] with n hn hvn
          obtain ⟨s, hs⟩ := (hl n).2.2 t
          have hsT : s ≤ T := by
            by_contra h
            have hh := (hl n).2.1 (lt_of_not_ge h)
            rw [hs] at hh
            exact (not_lt_of_gt hn) hh
          have hsI : s ∈ Set.Icc (0 : ℝ≥0) T := ⟨by positivity, hsT⟩
          have hh := hvn s hsI
          simp only [Function.comp_apply, hs, Real.dist_eq] at hh
          have htri := abs_sub_le (xs n t) (x s) 0
          simp only [sub_zero] at htri
          rw [abs_sub_comm (xs n t) (x s)] at htri
          linarith only [htri, hh, hC s hsI]
        have hsqrtTop : Tendsto (fun n : ℕ => Real.sqrt (n + 1 : ℕ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hSkScaled (xs : ℕ → RPath) (x : RPath)
            (hs : KurtzProtter91.Integrals.SkorohodTendsto xs x) (t : ℝ≥0) :
            Tendsto (fun n => xs n t / Real.sqrt (n + 1 : ℕ)) atTop (𝓝 (0 : ℝ)) := by
          obtain ⟨C, hC⟩ := hSkBound xs x hs t
          apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hsqrtTop :
            Tendsto (fun n : ℕ => C / Real.sqrt (n + 1 : ℕ)) atTop (𝓝 0))
          filter_upwards [hC] with n hn
          rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)
        have hArrivalProb (t : ℝ≥0) :
            TendstoInMeasure P (fun n ω => abar q n ω t) atTop (fun _ => (t : ℝ)) := by
          obtain ⟨S, mS, Q, U, V, hQ, hU, hV, hc⟩ := hHT.2.2.2.2.2
          letI : MeasurableSpace S := mS
          letI : IsProbabilityMeasure Q := hQ
          let Z : ℕ → S → ℝ := fun n s => (U n s).2 0 t / Real.sqrt (n + 1 : ℕ) + ρ n * t
          have hid (n : ℕ) : IdentDistrib (Z n) (fun ω => abar q n ω t) Q P := by
            have hh := (hU n).comp (u := fun x : State 1 =>
              x.2 0 t / Real.sqrt (n + 1 : ℕ) + ρ n * t) (by fun_prop)
            have heq : (fun ω => (one (adiff q ρ n ω)).2 0 t / Real.sqrt (n + 1 : ℕ) + ρ n * t) =
                (fun ω => abar q n ω t) := by
              funext ω
              simp only [one, adiff, abar]
              have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hs : Real.sqrt (n + 1 : ℕ) ≠ 0 := by positivity
              field_simp
              simp only [Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)]
              ring
            simpa only [Function.comp_def, heq] using hh
          have htend : ∀ᵐ s ∂Q, Tendsto (fun n => Z n s) atTop (𝓝 (t : ℝ)) := by
            filter_upwards [hc] with s hs
            have ha := hSkScaled (fun n => (U n s).2 0) ((V s).2 0) (hs.2 0) t
            simpa only [Z, zero_add, one_mul] using ha.add (hHT.1.mul_const (t : ℝ))
          have hm := tendstoInMeasure_of_tendsto_ae (fun n => (hid n).aestronglyMeasurable_fst) htend
          intro ε hε
          have he (n : ℕ) : Q {s | ε ≤ edist (Z n s) (t : ℝ)} =
              P {s | ε ≤ edist (abar q n s t) (t : ℝ)} :=
            (hid n).measure_mem_eq (measurableSet_le measurable_const (measurable_id.edist measurable_const))
          simpa only [← he] using hm ε hε
        have hselect (F : ℕ → Ω → ℝ) (hF : ∀ k, Measurable (F k))
            (K : Ω → ℕ) (hK : Measurable K) : Measurable (fun ω => F (K ω) ω) :=
          (measurable_from_prod_countable_right (f := fun x : ℕ × Ω => F x.1 x.2) hF).comp
            (hK.prodMk measurable_id)
        have hQmeas (n H : ℕ) (t : ℝ≥0) (htH : (t : ℝ) ≤ H) :
            Measurable (fun ω => (Q (q.sample n ω H) t : ℝ)) := by
          let F : ℕ → ℕ → Ω → ℝ := fun C A ω =>
            (∑ i ∈ Finset.Icc 1 (min C (n + 1)), if (t : ℝ) < q.residual i ω then (1 : ℝ) else 0) +
            (∑ i ∈ Finset.Icc 1 (C - (n + 1)), if (t : ℝ) < (q.sample n ω H).wt i + q.fresh i ω then (1 : ℝ) else 0) +
            ∑ i ∈ Finset.Icc 1 A, if (t : ℝ) < (q.sample n ω H).τ i + (q.sample n ω H).w i +
              q.fresh (C - (n + 1) + i) ω then (1 : ℝ) else 0
          have hF (C A : ℕ) : Measurable (F C A) := by
            apply Measurable.add
            · apply Measurable.add
              · exact Finset.measurable_sum _ (fun i _ => Measurable.ite
                  (measurableSet_lt measurable_const (q.residual_measurable i)) measurable_const measurable_const)
              · exact Finset.measurable_sum _ (fun i _ => Measurable.ite
                  (measurableSet_lt measurable_const ((q.initial_wait_measurable n H i).add (q.fresh_measurable i)))
                  measurable_const measurable_const)
            · exact Finset.measurable_sum _ (fun i _ => Measurable.ite
                (measurableSet_lt measurable_const (((q.arrival_measurable n H i).add (q.wait_measurable n H i)).add
                  (q.fresh_measurable (C - (n + 1) + i)))) measurable_const measurable_const)
          have hM := hselect (fun C ω => F C (q.arrivals n ω t) ω)
            (fun C => hselect (F C) (hF C) _ (q.arrivals_measurable n t))
            (fun ω => (q.sample n ω 0).Q₀) (q.count_measurable n)
          convert hM using 1
          funext ω
          simp only [Q, Nat.cast_add, ← Finset.sum_boole]
          rw [q.size, q.initial_agrees, q.horizon_agrees n ω H t htH]
          simp only [F, q.residual_eq, q.fresh_eq]
        have hqbarMeas (n : ℕ) : Measurable (fun ω => one (qbar q n ω)) := by
          apply measurable_const.prodMk
          apply measurable_pi_lambda
          intro i
          apply measurable_pi_lambda
          intro t
          have htH : (t : ℝ) ≤ (⌈(t : ℝ)⌉₊ + 1 : ℕ) :=
            (Nat.le_ceil (t : ℝ)).trans (by exact_mod_cast Nat.le_succ ⌈(t : ℝ)⌉₊)
          exact (hQmeas n _ t htH).div_const _
        have hAmono (p : SamplePath) : Monotone p.A := by
          intro a b hab
          by_cases h0 : p.A a = 0
          · simp [h0]
          · have hpos : 1 ≤ p.A a := by omega
            exact (hcount p b _ hpos).mp (((hcount p a _ hpos).mpr le_rfl).trans hab)
        have hQle (p : SamplePath) (t : ℝ) :
            Q p t ≤ p.Q₀ + p.A t := by
          have h1 := Finset.card_filter_le (Finset.Icc 1 (min p.Q₀ p.N)) (fun i => t < p.ηt i)
          have h2 := Finset.card_filter_le (Finset.Icc 1 (p.Q₀ - p.N)) (fun i => t < p.wt i + p.η i)
          have h3 := Finset.card_filter_le (Finset.Icc 1 (p.A t))
            (fun i => t < p.τ i + p.w i + p.η (p.Q₀ - p.N + i))
          simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2 h3
          unfold Q
          omega
        have hmaxScale (x N : ℝ) (hN : 0 < N) :
            max (x / N - 1) 0 = max (x - N) 0 / N := by
          have hh := max_div_div_right hN.le (x - N) 0
          simpa only [sub_div, div_self hN.ne', zero_div] using hh
        have hAInt (p : SamplePath) (t : ℝ) :
            Integrable (fun s : ℝ => (p.A (t - s) : ℝ)) (μ.restrict (Set.Ioc 0 t)) := by
          have hm : Antitone (fun s : ℝ => (p.A (t - s) : ℝ)) := by
            intro a b hab
            change (p.A (t - b) : ℝ) ≤ (p.A (t - a) : ℝ)
            exact_mod_cast hAmono p (show t - b ≤ t - a by linarith)
          apply Integrable.of_bound hm.measurable.aestronglyMeasurable (p.A t : ℝ)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast hAmono p (show t - s ≤ t by linarith [hs.1])
        have htailBounds (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) :
            0 ≤ G ν t ∧ G ν t ≤ 1 := by
          change 0 ≤ ν.real (Set.Ioi t) ∧ ν.real (Set.Ioi t) ≤ 1
          exact ⟨measureReal_nonneg, measureReal_le_one⟩
        have hIbound (p : SamplePath) (hN : 0 < p.N) (t δ : ℝ)
            (hi : |(p.Q₀ : ℝ) / p.N - 1| ≤ δ) :
            |I μ μ₀ p t / p.N - G μ₀ t| ≤ δ := by
          have hN' : (0 : ℝ) < p.N := by exact_mod_cast hN
          have hNne : (p.N : ℝ) ≠ 0 := hN'.ne'
          have hG0 := htailBounds μ₀ t
          have hG := htailBounds μ t
          by_cases hC : p.Q₀ ≤ p.N
          · have he : I μ μ₀ p t / p.N - G μ₀ t =
                ((p.Q₀ : ℝ) / p.N - 1) * G μ₀ t := by
              simp only [I, Nat.min_eq_left hC, Nat.sub_eq_zero_of_le hC,
                Nat.cast_zero, zero_mul, add_zero, F0bar, G]
              ring
            rw [he, abs_mul, abs_of_nonneg hG0.1]
            exact (mul_le_mul_of_nonneg_left hG0.2 (abs_nonneg _)).trans (by simpa using hi)
          · have hC' : p.N ≤ p.Q₀ := by omega
            have he : I μ μ₀ p t / p.N - G μ₀ t =
                ((p.Q₀ : ℝ) / p.N - 1) * G μ t := by
              simp only [I, Nat.min_eq_right hC', Nat.cast_sub hC',
                F0bar, G]
              field_simp
              ring
            rw [he, abs_mul, abs_of_nonneg hG.1]
            exact (mul_le_mul_of_nonneg_left hG.2 (abs_nonneg _)).trans (by simpa using hi)
        have hAGbound (p : SamplePath) (hN : 0 < p.N) (T δ : ℝ)
            (hδ : 0 ≤ δ) (hA : ∀ s ∈ Set.Icc (0 : ℝ) T, |(p.A s : ℝ) / p.N - s| ≤ δ) :
            ∀ t ∈ Set.Icc (0 : ℝ) T, |AG μ p t / p.N - Fe μ t| ≤ 2 * δ := by
          intro t ht
          have hN' : (0 : ℝ) < p.N := by exact_mod_cast hN
          have hintA := (hAInt p t).div_const (p.N : ℝ)
          have hintId : Integrable (fun s : ℝ => t - s) (μ.restrict (Set.Ioc 0 t)) :=
            ((integrable_const t).sub q.service_law.2.2.1).restrict
          have he : AG μ p t / p.N - Fe μ t =
              ((p.A t : ℝ) / p.N - t) * G μ 0 -
                ∫ s in Set.Ioc 0 t, ((p.A (t - s) : ℝ) / p.N - (t - s)) ∂μ := by
            rw [hAG, hFeIntegral t ht.1, integral_sub hintA hintId, integral_div]
            ring
          have hi : |∫ s in Set.Ioc 0 t, ((p.A (t - s) : ℝ) / p.N - (t - s)) ∂μ| ≤ δ := by
            have hh := norm_integral_le_of_norm_le_const (μ := μ.restrict (Set.Ioc 0 t)) (C := δ) (by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [Real.norm_eq_abs]
              exact hA (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩)
            have hm : (μ.restrict (Set.Ioc 0 t)).real Set.univ ≤ 1 := by
              rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter]
              exact measureReal_le_one
            have hb := mul_le_mul_of_nonneg_left hm hδ
            rw [Real.norm_eq_abs] at hh
            exact hh.trans (by simpa using hb)
          have hfirst : |((p.A t : ℝ) / p.N - t) * G μ 0| ≤ δ := by
            rw [abs_mul, abs_of_nonneg (htailBounds μ 0).1]
            exact (mul_le_mul_of_nonneg_left (htailBounds μ 0).2 (abs_nonneg _)).trans (by simpa using hA t ht)
          rw [he, sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by simpa only [abs_neg, two_mul] using add_le_add hfirst hi)
        have hqueueClose (p : SamplePath) (hN : 0 < p.N)
            (hp : NonIdling p) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
            (hi : |(p.Q₀ : ℝ) / p.N - 1| ≤ δ)
            (hA : ∀ t ∈ Set.Icc (0 : ℝ) T, |(p.A t : ℝ) / p.N - t| ≤ δ)
            (hW : ∀ t ∈ Set.Icc (0 : ℝ) T, |W0 μ₀ p t / p.N| ≤ δ)
            (hM : ∀ t ∈ Set.Icc (0 : ℝ) T, |M2 μ p t / p.N| ≤ δ) :
            ∀ t ∈ Set.Icc (0 : ℝ) T,
              |(Q p t : ℝ) / p.N - 1| ≤ (5 * Real.exp T / (1 - R)) * δ := by
          have hN' : (0 : ℝ) < p.N := by exact_mod_cast hN
          let f : ℝ → ℝ := fun t => (Q p t : ℝ) / p.N
          let C : ℝ := (p.Q₀ + p.A T : ℕ) / (p.N : ℝ)
          have hC : 0 ≤ C := by dsimp [C]; positivity
          have hf : ∀ t ∈ Set.Icc (0 : ℝ) T, |f t| ≤ C := by
            intro t ht
            rw [abs_of_nonneg (show 0 ≤ f t by dsimp [f]; positivity)]
            apply div_le_div_of_nonneg_right _ hN'.le
            exact_mod_cast (hQle p t).trans (Nat.add_le_add_left (hAmono p ht.2) p.Q₀)
          have hintRaw (t : ℝ) : Integrable
              (fun s : ℝ => max ((Q p (t - s) : ℝ) - p.N) 0)
              (μ.restrict (Set.Icc 0 t)) := by
            have hh := (integrable_finset_sum (Finset.Icc 1 (p.Q₀ - p.N))
              (fun i _ => hwaitIntegrable t 0 (p.wt i))).add
              (integrable_finset_sum (Finset.Icc 1 (p.A t))
              (fun i _ => hwaitIntegrable t (p.τ i) (p.τ i + p.w i)))
            apply hh.congr
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (hwaitFixed p hp t s hs).symm
          have hconv (t : ℝ) : (fun s : ℝ => max (f (t - s) - 1) 0) =
              (fun s => max ((Q p (t - s) : ℝ) - p.N) 0 / p.N) := by
            funext s
            exact hmaxScale _ _ hN'
          have hint (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) T) :
              Integrable (fun s : ℝ => max (f (t - s) - 1) 0) (μ.restrict (Set.Icc 0 t)) := by
            rw [hconv]
            exact (hintRaw t).div_const _
          have hdriver (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) :
              |f t - 1 - ∫ s in Set.Icc 0 t, max (f (t - s) - 1) 0 ∂μ| ≤ 5 * δ := by
            have hTail : G μ₀ t = 1 - Fe μ t := by
              rw [htailCDF, ← cdf_eq_real, heq t ht.1]
            have he : f t - 1 - (∫ s in Set.Icc 0 t, max (f (t - s) - 1) 0 ∂μ) =
                (I μ μ₀ p t / p.N - G μ₀ t) +
                W0 μ₀ p t / p.N + M2 μ p t / p.N +
                (AG μ p t / p.N - Fe μ t) := by
              rw [hconv, integral_div]
              dsimp only [f]
              rw [hsystem p hp t ht.1, hTail]
              ring
            rw [he]
            have hi' := hIbound p hN t δ hi
            have ha' := hAGbound p hN T δ hδ hA t ht
            have hw' := hW t ht
            have hm' := hM t ht
            have h1 := abs_add_le
              (I μ μ₀ p t / p.N - G μ₀ t)
              (W0 μ₀ p t / p.N)
            have h2 := abs_add_le
              ((I μ μ₀ p t / p.N - G μ₀ t) + W0 μ₀ p t / p.N)
              (M2 μ p t / p.N)
            have h3 := abs_add_le
              ((I μ μ₀ p t / p.N - G μ₀ t) +
                W0 μ₀ p t / p.N + M2 μ p t / p.N)
              (AG μ p t / p.N - Fe μ t)
            linarith only [h1, h2, h3, hi', ha', hw', hm']
          intro t ht
          have hh := hweighted f T C (5 * δ) hT hC (by positivity) hf hint hdriver t ht
          change |f t - 1| ≤ _
          convert hh using 1 <;> ring
        have hleRat (f : ℝ → ℝ) (hr : ∀ x, ContinuousWithinAt f (Set.Ici x) x)
            (B : ℝ) (hb : ∀ r : ℚ, f r ≤ B) : ∀ x : ℝ, f x ≤ B := by
          intro x
          have hpos (n : ℕ) : x < x + 1 / (n + 1 : ℝ) := lt_add_of_pos_right _ (by positivity)
          choose r hrx hxr using fun n => exists_rat_btwn (hpos n)
          have hu : Tendsto (fun n : ℕ => x + 1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
            simpa only [add_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).add
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          have ht : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 x) :=
            tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
              (fun n => (hrx n).le) (fun n => (hxr n).le)
          have hft : Tendsto (fun n => f (r n)) atTop (𝓝 (f x)) :=
            (hr x).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall (fun n => (hrx n).le)⟩)
          exact le_of_tendsto hft (Eventually.of_forall (fun n => hb (r n)))
        have hrightIndicator (a x : ℝ) : ContinuousWithinAt
            (fun r : ℝ => if a ≤ r then (1 : ℝ) else 0) (Set.Ici x) x := by
          by_cases h : a ≤ x
          · apply (continuousWithinAt_const (b := (1 : ℝ))).congr
            · intro y hy
              simp [h.trans hy]
            · simp [h]
          · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq
            · have hx : x < a := lt_of_not_ge h
              filter_upwards [(continuous_id.continuousAt.eventually_lt_const hx).filter_mono nhdsWithin_le_nhds] with y hy
              have hy' : y < a := hy
              simp [not_le.mpr hy']
            · simp [h]
        have hPrefixRight (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → ℝ) (k x : ℝ)
            (K : ℕ) : ContinuousWithinAt (fun r : ℝ =>
              |(∑ i ∈ Finset.range K, if X i ≤ r then (1 : ℝ) else 0) - k * ν.real (Set.Iic r)|)
              (Set.Ici x) x := by
          simp_rw [← cdf_eq_real ν]
          have hs : ContinuousWithinAt (fun r : ℝ => ∑ i ∈ Finset.range K,
              if X i ≤ r then (1 : ℝ) else 0) (Set.Ici x) x := by
            exact tendsto_finset_sum _ (fun i _ => hrightIndicator (X i) x)
          exact (hs.sub (((cdf ν).right_continuous x).const_mul k)).abs
        let D (ν : Measure ℝ) (X : ℕ → Ω → ℝ) (c : ℕ) (η : ℝ) (n : ℕ) : Set Ω :=
          {ω | ∀ k : ℕ, k ≤ c * (n + 1) → ∀ r : ℝ,
            |(∑ i ∈ Finset.range k, if X i ω ≤ r then (1 : ℝ) else 0) - k * ν.real (Set.Iic r)| ≤ η * (n + 1 : ℕ)}
        have hDmeas (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ)
            (hm : ∀ i, Measurable (X i)) (c n : ℕ) (η : ℝ) : MeasurableSet (D ν X c η n) := by
          have heq : D ν X c η n = ⋂ k : ℕ, ⋂ (_hk : k ≤ c * (n + 1)), ⋂ r : ℚ,
              {ω | |(∑ i ∈ Finset.range k, if X i ω ≤ (r : ℝ) then (1 : ℝ) else 0) -
                k * ν.real (Set.Iic (r : ℝ))| ≤ η * (n + 1 : ℕ)} := by
            ext ω
            simp only [D, Set.mem_setOf_eq, Set.mem_iInter]
            constructor
            · intro h k hk r
              exact h k hk r
            · intro h k hk
              exact hleRat _ (fun x => hPrefixRight ν (fun i => X i ω) k x k) _ (h k hk)
          rw [heq]
          apply MeasurableSet.iInter
          intro k
          apply MeasurableSet.iInter
          intro hk
          apply MeasurableSet.iInter
          intro r
          apply measurableSet_le _ measurable_const
          apply Measurable.abs
          apply Measurable.sub _ measurable_const
          exact Finset.measurable_sum _ (fun i _ => Measurable.ite
            (measurableSet_le (hm i) measurable_const) measurable_const measurable_const)
        have hmeasureAE (E : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (E n))
            (ha : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ E n) :
            Tendsto (fun n => P (E n)) atTop (𝓝 0) := by
          let f : ℕ → Ω → ℝ := fun n => (E n).indicator (fun _ => 1)
          have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hm n)
          have ht : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (0 : ℝ)) := by
            filter_upwards [ha] with ω hω
            apply tendsto_const_nhds.congr'
            filter_upwards [hω] with n hn
            simp only [f, Set.indicator_of_notMem hn]
          have hp := tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) ht
          have he (n : ℕ) : {ω | (1 / 2 : ℝ) ≤ dist (f n ω) 0} = E n := by
            ext ω
            by_cases h : ω ∈ E n <;> norm_num [f, h, Real.dist_eq]
          simpa only [he] using (tendstoInMeasure_iff_dist.mp hp) (1 / 2) (by norm_num)
        have hDprob (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ)
            (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
            (hd : ∀ i, Measure.map (X i) P = ν) (c : ℕ) (η : ℝ) (hη : 0 < η) :
            Tendsto (fun n => P ((D ν X c η n)ᶜ)) atTop (𝓝 0) := by
          apply hmeasureAE _ (fun n => (hDmeas ν X hm c n η).compl)
          filter_upwards [hGC ν X hm hind hd] with ω hω
          simpa only [D, Set.mem_compl_iff, Set.mem_setOf_eq, not_not] using hGCprefix ν (fun i => X i ω) hω c η hη
        have hProbAnd (G H : ℕ → Set Ω)
            (hG : Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0))
            (hH : Tendsto (fun n => P ((H n)ᶜ)) atTop (𝓝 0)) :
            Tendsto (fun n => P ((G n ∩ H n)ᶜ)) atTop (𝓝 0) := by
          have hh := hG.add hH
          simp only [add_zero] at hh
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
            (Eventually.of_forall (fun _ => zero_le))
          exact Eventually.of_forall (fun n => by rw [Set.compl_inter]; exact measure_union_le _ _)
        have hProbAll {ι : Type} [Fintype ι] (G : ι → ℕ → Set Ω)
            (hG : ∀ i, Tendsto (fun n => P ((G i n)ᶜ)) atTop (𝓝 0)) :
            Tendsto (fun n => P ((⋂ i, G i n)ᶜ)) atTop (𝓝 0) := by
          have hh : Tendsto (fun n => ∑ i, P ((G i n)ᶜ)) atTop (𝓝 0) := by
            simpa using tendsto_finset_sum Finset.univ (fun i _ => hG i)
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
            (Eventually.of_forall (fun _ => zero_le))
          apply Eventually.of_forall
          intro n
          rw [Set.compl_iInter]
          simpa only [tsum_fintype] using measure_iUnion_le (fun i => (G i n)ᶜ)
        have hArrivalGood (H : ℕ) (δ : ℝ) (hδ : 0 < δ) :
            ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet (G n)) ∧
              Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0) ∧
              ∀ n ω, ω ∈ G n → ∀ t : ℝ≥0, (t : ℝ) ≤ H → |abar q n ω t - t| ≤ δ := by
          obtain ⟨m₀, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 2 by positivity)
          let m : ℕ := m₀ + 1
          have hmpos : 0 < m := by omega
          have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
          let τ : Fin (H * m + 2) → ℝ≥0 := fun i => ⟨(i : ℕ) / (m : ℝ), by positivity⟩
          let G₀ : Fin (H * m + 2) → ℕ → Set Ω := fun i n => {ω | |abar q n ω (τ i) - τ i| ≤ δ / 2}
          let G : ℕ → Set Ω := fun n => ⋂ i, G₀ i n
          have hmeas (n : ℕ) : MeasurableSet (G n) := by
            apply MeasurableSet.iInter
            intro i
            exact measurableSet_le (((((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (q.arrivals_measurable n (τ i))).div_const _)).sub measurable_const).abs measurable_const
          have hprob (i : Fin (H * m + 2)) : Tendsto (fun n => P ((G₀ i n)ᶜ)) atTop (𝓝 0) := by
            have hh := (tendstoInMeasure_iff_dist.mp (hArrivalProb (τ i))) (δ / 2) (by positivity)
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
              (Eventually.of_forall (fun _ => zero_le))
            exact Eventually.of_forall (fun n => measure_mono (by
              intro ω hω
              change δ / 2 ≤ dist (abar q n ω (τ i)) (τ i)
              rw [Real.dist_eq]
              change ¬|abar q n ω (τ i) - (τ i : ℝ)| ≤ δ / 2 at hω
              exact (lt_of_not_ge hω).le))
          refine ⟨G, hmeas, hProbAll G₀ hprob, ?_⟩
          intro n ω hω t ht
          have hgrid : ∀ i, |abar q n ω (τ i) - τ i| ≤ δ / 2 := by
            simpa only [G, G₀, Set.mem_iInter, Set.mem_setOf_eq] using hω
          let j : ℕ := ⌊(m : ℝ) * (t : ℝ)⌋₊
          have hj : j ≤ H * m := Nat.floor_le_of_le (by
            rw [Nat.cast_mul]
            nlinarith only [ht, hmR.le])
          let lo : Fin (H * m + 2) := ⟨j, by omega⟩
          let hi : Fin (H * m + 2) := ⟨j + 1, by omega⟩
          have hlo : τ lo ≤ t := by
            change (j : ℝ) / m ≤ t
            apply (div_le_iff₀ hmR).mpr
            have hh := Nat.floor_le (show (0 : ℝ) ≤ (m : ℝ) * t by positivity)
            simpa only [j, mul_comm] using hh
          have hhi : t ≤ τ hi := by
            change (t : ℝ) ≤ (j + 1 : ℕ) / (m : ℝ)
            apply (le_div_iff₀ hmR).mpr
            have hh := (Nat.lt_floor_add_one ((m : ℝ) * t)).le
            simpa only [j, Nat.cast_add, Nat.cast_one, mul_comm] using hh
          have hmono : Monotone (abar q n ω) := by
            intro a b hab
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n + 1))
            exact_mod_cast q.arrivals_mono n ω hab
          have hbL := hmono hlo
          have hbU := hmono hhi
          have hL := abs_le.mp (hgrid lo)
          have hU := abs_le.mp (hgrid hi)
          have hwidth : ((τ hi : ℝ) - τ lo) = 1 / (m : ℝ) := by
            change ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ)
            push_cast
            ring
          have hm' : 1 / (m : ℝ) < δ / 2 := by simpa only [m, Nat.cast_add, Nat.cast_one] using hm
          have hloR : (τ lo : ℝ) ≤ t := hlo
          have hhiR : (t : ℝ) ≤ τ hi := hhi
          apply abs_le.mpr
          constructor <;> linarith only [hbL, hbU, hL.1, hL.2, hU.1, hU.2, hloR, hhiR, hwidth, hm']
        have hblockParameters (c : ℕ) (ε : ℝ) (hε : 0 < ε) :
            ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
              ∀ (X r : ℕ → ℝ) (k : ℕ), k ≤ c * (n + 1) → Antitone r →
              (∀ j, j ≤ k → ∀ s,
                |(∑ i ∈ Finset.range j, if X i ≤ s then (1 : ℝ) else 0) - j * μ.real (Set.Iic s)| ≤ η * (n + 1 : ℕ)) →
              |∑ i ∈ Finset.range k, ((if X i ≤ r i then (1 : ℝ) else 0) - μ.real (Set.Iic (r i)))| ≤ ε * (n + 1 : ℕ) := by
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 4 by positivity)
          let d : ℕ := m + 1
          let B : ℕ := c * d
          let η : ℝ := ε / (4 * (B + 1 : ℕ))
          have hd : 0 < d := by omega
          have hη : 0 < η := by dsimp [η]; positivity
          refine ⟨η, hη, ?_⟩
          have hnatTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
          have hlarge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (ε / 4) * n :=
            (Tendsto.const_mul_atTop (by positivity : 0 < ε / 4) hnatTop).eventually_ge_atTop 1
          filter_upwards [hlarge] with n hnlarge
          intro X r k hk hr hp
          let N : ℕ := n + 1
          let L : ℕ := N / d + 1
          have hNL : N ≤ d * L := by
            have hmod := Nat.div_add_mod N d
            have hmod' := Nat.mod_lt N hd
            dsimp [L]
            nlinarith
          have hkBL : k ≤ B * L := hk.trans (by
            simpa only [B, N, Nat.mul_assoc] using Nat.mul_le_mul_left c hNL)
          have hb := hblocks (fun s => μ.real (Set.Iic s))
            (fun a b hab => measureReal_mono (Set.Iic_subset_Iic.mpr hab))
            (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) X r hr k B L hkBL (η * N) hp
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd
          have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
            apply (le_div_iff₀ hdR).mpr
            exact_mod_cast Nat.div_mul_le_self N d
          have hL : (L : ℝ) ≤ (N : ℝ) / d + 1 := by dsimp [L]; push_cast; linarith only [hdiv]
          have hm' : 1 / (d : ℝ) < ε / 4 := by simpa only [d, Nat.cast_add, Nat.cast_one] using hm
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have hsmall := mul_le_mul_of_nonneg_left hm'.le hN0
          have hNlarge : 1 ≤ (ε / 4) * (N : ℝ) := by dsimp [N]; push_cast; nlinarith only [hnlarge, hε]
          have hLsmall : (L : ℝ) ≤ (ε / 2) * N := by rw [mul_one_div] at hsmall; linarith only [hsmall, hL, hNlarge]
          have hηeq : η * (4 * ((B + 1 : ℕ) : ℝ)) = ε := div_mul_cancel₀ ε (by positivity)
          have hcoeff : 2 * (B : ℝ) * η ≤ ε / 2 := by
            simp only [Nat.cast_add, Nat.cast_one] at hηeq
            nlinarith only [hηeq, hη]
          have hcoefN := mul_le_mul_of_nonneg_right hcoeff hN0
          nlinarith only [hb, hLsmall, hcoefN]
        have hWprefix (p : SamplePath) (t : ℝ) :
            W0 μ₀ p t = -∑ j ∈ Finset.range (min p.Q₀ p.N),
              ((if p.ηt (j + 1) ≤ t then (1 : ℝ) else 0) - μ₀.real (Set.Iic t)) := by
          unfold W0
          rw [hsumShift, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          change (if t < p.ηt (j + 1) then (1 : ℝ) else 0) - G μ₀ t = _
          rw [htailCDF]
          by_cases h : p.ηt (j + 1) ≤ t
          · simp [h, not_lt.mpr h]
          · simp [h, lt_of_not_ge h]
        have hfluidGood (H : ℕ) (ε : ℝ) (hε : 0 < ε) :
            ∃ G : ℕ → Set Ω, (∀ n, MeasurableSet (G n)) ∧
              Tendsto (fun n => P ((G n)ᶜ)) atTop (𝓝 0) ∧
              ∀ n, ∀ᵐ ω ∂P, ω ∈ G n → ∀ t : ℝ≥0, (t : ℝ) ≤ H → |qbar q n ω t - 1| ≤ ε := by
          let K : ℝ := 5 * Real.exp (H : ℝ) / (1 - R)
          have hK : 0 < K := by dsimp [K]; exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sub_pos.mpr hR1)
          let δ : ℝ := min (1 / 2) (ε / (2 * K))
          have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
          have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
          have hδK : K * δ ≤ ε := by
            have hh := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp (min_le_right (1 / 2 : ℝ) (ε / (2 * K)))
            change δ * (2 * K) ≤ ε at hh
            nlinarith only [hh, hε]
          obtain ⟨η, hη, hparam⟩ := hblockParameters (H + 4) δ hδ
          obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hparam
          obtain ⟨A, hAm, hAp, hAb⟩ := hArrivalGood H δ hδ
          let I : ℕ → Set Ω := fun n => {ω | |q0bar q n ω - 1| ≤ δ}
          let X : ℕ → Ω → ℝ := fun j => q.fresh (j + 1)
          let Y : ℕ → Ω → ℝ := fun j => q.residual (j + 1)
          let G₀ : ℕ → Set Ω := fun n => ((I n ∩ A n) ∩ D μ₀ Y 1 δ n) ∩ D μ X (H + 4) η n
          let G : ℕ → Set Ω := fun n => if N₀ ≤ n then G₀ n else ∅
          have hIm (n : ℕ) : MeasurableSet (I n) :=
            measurableSet_le (((((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (q.count_measurable n)).div_const _)).sub measurable_const).abs measurable_const
          have hIp : Tendsto (fun n => P ((I n)ᶜ)) atTop (𝓝 0) := by
            have hh := (tendstoInMeasure_iff_dist.mp hinitProb) δ hδ
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
              (Eventually.of_forall (fun _ => zero_le))
            exact Eventually.of_forall (fun n => measure_mono (by
              intro ω hω
              change δ ≤ dist (q0bar q n ω) 1
              rw [Real.dist_eq]
              change ¬|q0bar q n ω - 1| ≤ δ at hω
              exact (lt_of_not_ge hω).le))
          have hYm (n : ℕ) := hDmeas μ₀ Y (fun i => q.residual_measurable (i + 1)) 1 n δ
          have hXm (n : ℕ) := hDmeas μ X (fun i => q.fresh_measurable (i + 1)) (H + 4) n η
          have hYp := hDprob μ₀ Y (fun i => q.residual_measurable (i + 1)) q.residual_iid q.residual_dist 1 δ hδ
          have hXp := hDprob μ X (fun i => q.fresh_measurable (i + 1)) q.fresh_iid q.fresh_dist (H + 4) η hη
          have hG₀m (n : ℕ) : MeasurableSet (G₀ n) := ((hIm n).inter (hAm n)).inter (hYm n) |>.inter (hXm n)
          have hG₀p : Tendsto (fun n => P ((G₀ n)ᶜ)) atTop (𝓝 0) :=
            hProbAnd _ _ (hProbAnd _ _ (hProbAnd I A hIp hAp) hYp) hXp
          refine ⟨G, (fun n => by dsimp [G]; split_ifs <;> first | exact hG₀m n | exact MeasurableSet.empty), ?_, ?_⟩
          · apply hG₀p.congr'
            filter_upwards [eventually_ge_atTop N₀] with n hn
            simp only [G, if_pos hn]
          · intro n
            filter_upwards [ae_all_iff.mpr (q.fcfs n)] with ω hfcfs
            intro hω
            have hn : N₀ ≤ n := by
              by_contra hn
              simpa only [G, if_neg hn, Set.mem_empty_iff_false] using hω
            simp only [G, if_pos hn] at hω
            rcases hω with ⟨⟨⟨hI, hA⟩, hY⟩, hX⟩
            let p := q.sample n ω H
            have hp : IsFCFS p := hfcfs H
            have hNp : 0 < p.N := hp.1
            have hNR : (0 : ℝ) < p.N := by exact_mod_cast hNp
            have hNreal : (0 : ℝ) < (n + 1 : ℕ) := by positivity
            have hi : |(p.Q₀ : ℝ) / p.N - 1| ≤ δ := by
              simpa only [p, q.initial_agrees, q.size, q0bar, I, Set.mem_setOf_eq] using hI
            have ha : ∀ t ∈ Set.Icc (0 : ℝ) H, |(p.A t : ℝ) / p.N - t| ≤ δ := by
              intro t ht
              have hh := hAb n ω hA ⟨t, ht.1⟩ ht.2
              dsimp only [abar] at hh
              have he := q.horizon_agrees n ω H ⟨t, ht.1⟩ ht.2
              have he' : (q.sample n ω H).A t = q.arrivals n ω ⟨t, ht.1⟩ := by
                exact he
              dsimp only [p]
              rw [q.size, he']
              exact hh
            have htotal : p.Q₀ + p.A H ≤ (H + 4) * (n + 1) := by
              have hc := (div_le_iff₀ hNR).mp (show (p.Q₀ : ℝ) / p.N ≤ 1 + δ by linarith [(abs_le.mp hi).2])
              have harr := (div_le_iff₀ hNR).mp (show (p.A (H : ℝ) : ℝ) / p.N ≤ H + δ by
                linarith [(abs_le.mp (ha H ⟨by positivity, le_rfl⟩)).2])
              have hd := mul_le_mul_of_nonneg_right hδ1 hNR.le
              have hsize : (p.N : ℝ) = (n + 1 : ℕ) := by exact_mod_cast q.size n ω H
              push_cast at hsize
              have hh : ((p.Q₀ + p.A H : ℕ) : ℝ) ≤ ((H + 4 : ℕ) : ℝ) * (n + 1 : ℕ) := by
                push_cast
                rw [← hsize]
                nlinarith only [hc, harr, hd, hNR]
              exact_mod_cast hh
            have hw : ∀ t ∈ Set.Icc (0 : ℝ) H, |W0 μ₀ p t / p.N| ≤ δ := by
              intro t ht
              have hk : min p.Q₀ p.N ≤ 1 * (n + 1) := by
                rw [one_mul, ← q.size n ω H]
                exact min_le_right _ _
              have hh := hY (min p.Q₀ p.N) hk t
              change |(∑ i ∈ Finset.range (min p.Q₀ p.N), if Y i ω ≤ t then (1 : ℝ) else 0) -
                min p.Q₀ p.N * μ₀.real (Set.Iic t)| ≤ δ * (n + 1 : ℕ) at hh
              rw [abs_div, hWprefix, abs_neg, abs_of_pos hNR]
              apply (div_le_iff₀ hNR).mpr
              rw [q.size n ω H]
              simpa only [p, q.size, q.residual_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hh
            have hm : ∀ t ∈ Set.Icc (0 : ℝ) H, |M2 μ p t / p.N| ≤ δ := by
              intro t ht
              let k : ℕ := p.Q₀ - p.N + p.A t
              have hk : k ≤ (H + 4) * (n + 1) := by
                apply le_trans _ htotal
                exact Nat.add_le_add (Nat.sub_le _ _) (hAmono p ht.2)
              have hr : Antitone (fun j => t - entry p j) := by
                intro a b hab
                exact sub_le_sub_left (hentryMono p hp hab) t
              have hh := hN₀ n hn (fun j => X j ω) (fun j => t - entry p j) k hk hr
                (fun j hj s => hX j (hj.trans hk) s)
              rw [abs_div, hm2Prefix, abs_neg, abs_of_pos hNR]
              apply (div_le_iff₀ hNR).mpr
              rw [q.size n ω H]
              simpa only [p, q.size, q.fresh_eq, X, k] using hh
            intro t ht
            rw [hqbarLocal n ω hfcfs H t ht]
            have hh := hqueueClose p hNp hp.2.2.2.1 H δ (by positivity) hδ.le hi ha hw hm t ⟨t.coe_nonneg, ht⟩
            simpa only [p, q.size] using hh.trans hδK
        choose Ggrid hGgridM hGgridP hGgridClose using fun m : ℕ =>
          hfluidGood m (1 / (m + 1 : ℝ)) (by positivity)
        have hchooseN (m : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
            P ((Ggrid m n)ᶜ) ≤ ENNReal.ofReal (1 / (m + 1 : ℝ)) := by
          apply eventually_atTop.mp
          exact (hGgridP m).eventually_le_const (ENNReal.ofReal_pos.mpr (by positivity))
        choose Nstar hNstar using hchooseN
        let mstar : ℕ → ℕ := fun n => Nat.findGreatest (fun m => Nstar m ≤ n) n
        have hmstar : Tendsto mstar atTop atTop := by
          apply tendsto_atTop.mpr
          intro m
          filter_upwards [eventually_ge_atTop (max m (Nstar m))] with n hn
          exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
        let Gstar : ℕ → Set Ω := fun n => Ggrid (mstar n) n
        have hGstarM (n : ℕ) : MeasurableSet (Gstar n) := hGgridM _ _
        have htolstar : Tendsto (fun n => 1 / (mstar n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hmstar
        have hGstarP : Tendsto (fun n => P ((Gstar n)ᶜ)) atTop (𝓝 0) := by
          have hh : Tendsto (fun n => ENNReal.ofReal (1 / (mstar n + 1 : ℝ))) atTop (𝓝 0) := by
            simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp htolstar
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
            (Eventually.of_forall (fun _ => zero_le))
          filter_upwards [eventually_ge_atTop (Nstar 0)] with n hn
          exact hNstar (mstar n) n (Nat.findGreatest_spec (P := fun m => Nstar m ≤ n) (Nat.zero_le n) hn)
        have hGstarClose (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ Gstar n →
            ∀ t : ℝ≥0, (t : ℝ) ≤ mstar n → |qbar q n ω t - 1| ≤ 1 / (mstar n + 1 : ℝ) :=
          hGgridClose _ _
        let Cnd : Set Ω → Measure Ω := fun s => if P s = 0 then P else P[|s]
        have hCndProb (s : Set Ω) : IsProbabilityMeasure (Cnd s) := by
          dsimp only [Cnd]
          split_ifs with h
          · infer_instance
          · exact cond_isProbabilityMeasure h
        have hCndAC (s : Set Ω) : Cnd s ≪ P := by
          dsimp only [Cnd]
          split_ifs
          · exact Measure.AbsolutelyContinuous.rfl
          · exact cond_absolutelyContinuous
        have hCndMass (s : Set Ω) (hs : MeasurableSet s) (B : Set Ω) :
            P s * Cnd s B = P (s ∩ B) := by
          dsimp only [Cnd]
          by_cases h : P s = 0
          · rw [if_pos h, h, zero_mul]
            exact (measure_mono_null Set.inter_subset_left h).symm
          · rw [if_neg h, mul_comm]
            exact cond_mul_eq_inter hs B P
        have hcoupling : ∃ (S : Type) (_ : MeasurableSpace S) (R : Measure S)
            (U : ℕ → S → State 1) (V : S → State 1),
            IsProbabilityMeasure R ∧ (∀ n, IdentDistrib (U n) (fun ω => one (qbar q n ω)) R P) ∧
            IdentDistrib V (fun _ : Ω => one (fun _ => 1)) R P ∧
            ∀ᵐ ω ∂ R, ProductJ1 (fun n => U n ω) (V ω) := by
          let ν : ℕ × Bool → Measure Ω := fun i => Cnd (if i.2 then Gstar i.1 else (Gstar i.1)ᶜ)
          letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => hCndProb _
          let Q : Measure ((ℕ × Bool) → Ω) := Measure.infinitePi ν
          letI : IsProbabilityMeasure Q := inferInstance
          let S : Type := ↥unitInterval × ((ℕ × Bool) → Ω)
          let R' : Measure S := (volume : Measure ↥unitInterval).prod Q
          letI : IsProbabilityMeasure R' := inferInstance
          let a : ℕ → ↥unitInterval := fun n => ⟨(P ((Gstar n)ᶜ)).toReal,
            ENNReal.toReal_nonneg, by change P.real ((Gstar n)ᶜ) ≤ 1; exact measureReal_le_one⟩
          let U : ℕ → S → State 1 := fun n s =>
            if s.1 ≤ a n then one (qbar q n (s.2 (n, false))) else one (qbar q n (s.2 (n, true)))
          have hUm (n : ℕ) : Measurable (U n) :=
            Measurable.ite (measurableSet_le measurable_fst measurable_const)
              ((hqbarMeas n).comp ((measurable_pi_apply (n, false)).comp measurable_snd))
              ((hqbarMeas n).comp ((measurable_pi_apply (n, true)).comp measurable_snd))
          have hEval (i : ℕ × Bool) : MeasurePreserving (fun y : (ℕ × Bool) → Ω => y i) Q (ν i) :=
            measurePreserving_eval_infinitePi ν i
          have hEvalSet (i : ℕ × Bool) (B : Set Ω) (hB : MeasurableSet B) :
              Q ((fun y : (ℕ × Bool) → Ω => y i) ⁻¹' B) = ν i B := by
            have hh := congrArg (fun M : Measure Ω => M B) (hEval i).map_eq
            rwa [Measure.map_apply (measurable_pi_apply i) hB] at hh
          have hvolB (n : ℕ) : (volume : Measure ↥unitInterval) (Set.Iic (a n)) = P ((Gstar n)ᶜ) := by
            rw [unitInterval.volume_Iic]
            exact ENNReal.ofReal_toReal (measure_ne_top _ _)
          have hvolG (n : ℕ) : (volume : Measure ↥unitInterval) (Set.Iic (a n))ᶜ = P (Gstar n) := by
            rw [Set.compl_Iic, unitInterval.volume_Ioi]
            change ENNReal.ofReal (1 - (P ((Gstar n)ᶜ)).toReal) = P (Gstar n)
            have hh := probReal_compl_eq_one_sub (μ := P) (hGstarM n)
            simp only [measureReal_def] at hh
            have he : 1 - (P ((Gstar n)ᶜ)).toReal = (P (Gstar n)).toReal := by linarith only [hh]
            rw [he, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          have hIdent (n : ℕ) : IdentDistrib (U n) (fun ω => one (qbar q n ω)) R' P := by
            refine ⟨(hUm n).aemeasurable, (hqbarMeas n).aemeasurable, ?_⟩
            apply Measure.ext
            intro B hB
            rw [Measure.map_apply (hUm n) hB, Measure.map_apply (hqbarMeas n) hB]
            let E : Set Ω := (fun ω => one (qbar q n ω)) ⁻¹' B
            have hE : MeasurableSet E := (hqbarMeas n) hB
            let EB : Set ((ℕ × Bool) → Ω) := (fun y => y (n, false)) ⁻¹' E
            let EG : Set ((ℕ × Bool) → Ω) := (fun y => y (n, true)) ⁻¹' E
            have hEB : MeasurableSet EB := (measurable_pi_apply _) hE
            have hEG : MeasurableSet EG := (measurable_pi_apply _) hE
            have he : (U n) ⁻¹' B = (Set.Iic (a n) ×ˢ EB) ∪ ((Set.Iic (a n))ᶜ ×ˢ EG) := by
              ext s
              rcases s with ⟨u, y⟩
              change ((if u ≤ a n then one (qbar q n (y (n, false))) else one (qbar q n (y (n, true)))) ∈ B) ↔
                ((u ≤ a n ∧ one (qbar q n (y (n, false))) ∈ B) ∨
                  (¬u ≤ a n ∧ one (qbar q n (y (n, true))) ∈ B))
              by_cases hs : u ≤ a n <;> simp [hs]
            have hd : Disjoint (Set.Iic (a n) ×ˢ EB) ((Set.Iic (a n))ᶜ ×ˢ EG) := by
              apply Set.disjoint_left.mpr
              rintro s ⟨h1, _⟩ ⟨h2, _⟩
              exact h2 h1
            rw [he, measure_union hd (measurableSet_Iic.compl.prod hEG), Measure.prod_prod, Measure.prod_prod,
              hvolB, hvolG, hEvalSet _ E hE, hEvalSet _ E hE]
            change P ((Gstar n)ᶜ) * Cnd ((Gstar n)ᶜ) E + P (Gstar n) * Cnd (Gstar n) E = P E
            rw [hCndMass _ (hGstarM n).compl, hCndMass _ (hGstarM n)]
            have hd' : Disjoint ((Gstar n)ᶜ ∩ E) (Gstar n ∩ E) := by
              apply Set.disjoint_left.mpr
              rintro ω ⟨h1, _⟩ ⟨h2, _⟩
              exact h1 h2
            rw [← measure_union hd' ((hGstarM n).inter hE)]
            congr 1
            ext ω
            simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
            tauto
          have hEvalR (i : ℕ × Bool) : MeasurePreserving (fun s : S => s.2 i) R' (ν i) :=
            (hEval i).comp measurePreserving_snd
          have hEvalP (i : ℕ × Bool) : Measure.QuasiMeasurePreserving (fun s : S => s.2 i) R' P :=
            (hEvalR i).quasiMeasurePreserving.mono_right (hCndAC _)
          have hAdm : ∀ᵐ s ∂ R', ∀ n b, Admissible (one (qbar q n (s.2 (n, b)))) :=
            ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun b => (hEvalP (n, b)).ae (hprelimAdm n)))
          have hClose : ∀ᵐ s ∂ R', ∀ n, s.2 (n, true) ∈ Gstar n →
              ∀ t : ℝ≥0, (t : ℝ) ≤ mstar n →
                |qbar q n (s.2 (n, true)) t - 1| ≤ 1 / (mstar n + 1 : ℝ) :=
            ae_all_iff.mpr (fun n => (hEvalP (n, true)).ae (hGstarClose n))
          have hMem : ∀ᵐ s ∂ R', ∀ n, P (Gstar n) ≠ 0 → s.2 (n, true) ∈ Gstar n := by
            apply ae_all_iff.mpr
            intro n
            apply (hEvalR (n, true)).quasiMeasurePreserving.ae
              (p := fun ω : Ω => P (Gstar n) ≠ 0 → ω ∈ Gstar n)
            by_cases hz : P (Gstar n) = 0
            · exact Eventually.of_forall (fun _ h => (h hz).elim)
            · have hh : ∀ᵐ ω ∂ν (n, true), ω ∈ Gstar n := by
                change ∀ᵐ ω ∂Cnd (Gstar n), ω ∈ Gstar n
                dsimp only [Cnd]
                rw [if_neg hz]
                exact ae_cond_mem (hGstarM n)
              exact hh.mono (fun _ h _ => h)
          have hu : ∀ᵐ s ∂ R', (0 : ℝ) < s.1 := by
            apply (measurePreserving_fst (μ := (volume : Measure ↥unitInterval)) (ν := Q)).quasiMeasurePreserving.ae
              (p := fun u : ↥unitInterval => (0 : ℝ) < u)
            have hh : ∀ᵐ u : ↥unitInterval ∂volume, u ≠ 0 := by
              exact (volume : Measure ↥unitInterval).ae_ne 0
            filter_upwards [hh] with u hu
            have hne : (u : ℝ) ≠ 0 := fun h => hu (Subtype.ext h)
            exact lt_of_le_of_ne u.property.1 hne.symm
          have hbadReal : Tendsto (fun n => (P ((Gstar n)ᶜ)).toReal) atTop (𝓝 (0 : ℝ)) :=
            (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr hGstarP
          have hConv : ∀ᵐ s ∂ R', ProductJ1 (fun n => U n s) (one (fun _ => 1)) := by
            filter_upwards [hAdm, hClose, hMem, hu] with s hsAdm hsClose hsMem hsu
            constructor
            · change Tendsto (fun n => (U n s).1) atTop (𝓝 (0 : ℝ))
              have he : (fun n => (U n s).1) = fun _ => (0 : ℝ) := by
                funext n
                dsimp only [U]
                split_ifs <;> rfl
              rw [he]
              exact tendsto_const_nhds
            · intro i
              have hUn (n : ℕ) : Admissible (U n s) := by
                dsimp only [U]
                split_ifs
                · exact hsAdm n false
                · exact hsAdm n true
              refine ⟨(fun n => hUn n i), hconstCadlag, (fun _ => id),
                (fun _ => ⟨continuous_id, strictMono_id, Function.surjective_id⟩), ?_, ?_⟩
              · intro T
                rw [Metric.tendstoUniformlyOn_iff]
                intro ε hε
                have hH : ∀ᶠ n : ℕ in atTop, (T : ℝ) ≤ mstar n :=
                  (tendsto_natCast_atTop_atTop.comp hmstar).eventually_ge_atTop T
                filter_upwards [hH, htolstar.eventually_lt_const hε, hbadReal.eventually_lt_const hsu] with n hnH hnε hnu
                have hsnot : ¬s.1 ≤ a n := not_le.mpr hnu
                have hpg : P (Gstar n) ≠ 0 := by
                  intro hz
                  have he : P ((Gstar n)ᶜ) = 1 := by
                    rw [measure_compl (hGstarM n) (measure_ne_top _ _), measure_univ, hz]
                    simp
                  have hgt : (1 : ℝ) < s.1 := by simpa only [he, ENNReal.toReal_one] using hnu
                  exact (not_lt_of_ge s.1.property.2) hgt
                have hgn := hsMem n hpg
                intro t ht
                have htH : (t : ℝ) ≤ mstar n := (show (t : ℝ) ≤ T from ht.2).trans hnH
                have hb := hsClose n hgn t htH
                rw [Real.dist_eq]
                change |(1 : ℝ) - (U n s).2 i t| < ε
                rw [show U n s = one (qbar q n (s.2 (n, true))) by exact if_neg hsnot]
                change |(1 : ℝ) - qbar q n (s.2 (n, true)) t| < ε
                rw [abs_sub_comm]
                exact hb.trans_lt hnε
              · intro T
                rw [Metric.tendstoUniformlyOn_iff]
                intro ε hε
                exact Eventually.of_forall (fun n t ht => by simpa using hε)
          refine ⟨S, inferInstance, R', U, (fun _ => one (fun _ => 1)), inferInstance, hIdent, ?_, hConv⟩
          exact ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, by simp⟩
        exact ⟨hprelimAdm, hlimAdm, hcoupling⟩

      )
