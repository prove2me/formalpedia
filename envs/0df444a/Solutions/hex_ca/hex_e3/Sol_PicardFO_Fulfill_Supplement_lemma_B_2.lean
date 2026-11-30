-- Prove2me | solution 1 for PicardFO.Fulfill.Supplement.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:44.328292+00:00
-- url     : https://prove2.me/submissions/126c42c3-a76d-4660-9a40-431fd517a35a

import Mathlib
import Definitions.hex_ce.hex_0e.Def_PicardFO_Fulfill_Supplement_Picard

open PicardFO
open PicardFO.Fulfill
open PicardFO.Fulfill.Supplement

/-- B.2 for numerical actions, with arbitrary previous cache β. The first sweep
is iteration k, α its cache; the next two sweeps are k+1 and k+2. -/
theorem solution {N : ℕ} {Ω ι : Type*}
    (D : Model N Ω) (P : Policy N Ω) (x : Stock N) (ω : ℕ → Ω)
    (own : Fin N → ι) (T t₁ : ℕ) (β : ℕ → Action)
    (hP : P.Admissible D) (hx : D.Valid x)
    (ht₁ : 1 ≤ t₁) (ht₁T : t₁ ≤ T)
    (hpositive : 0 < (Model.sourceAction (D.sequential P x ω) t₁).1)
    (hlocal : ∀ (m : ι) (t : ℕ), t < T →
      (D.process P x ω own β m t).2 = (D.sequential P x ω t).2)
    (hprefix : ∀ (m : ι) (t : ℕ), t < t₁ →
      (D.process P x ω own β m t).1 = (D.sequential P x ω t).1) :
    let α := D.sweep P x ω own β
    let α' := D.sweep P x ω own α
    let α'' := D.sweep P x ω own α'
    ∀ t : ℕ, t₁ < t → t ≤ D.nextReplenishment P x ω T t₁ →
      (Model.sourceAction α'' t).1 = (Model.sourceAction (D.sequential P x ω) t).1 := by
        classical
        intro α α' α'' t ht1 ht2
        obtain ⟨hs0, hsS, hSW, hcap, hdem, hreq⟩ := hP
        have hseqS : ∀ u, D.system.seqState (P.action D) x ω (u+1) =
            D.transition (D.system.seqState (P.action D) x ω u) (D.sequential P x ω u) (ω u) :=
          fun u => rfl
        have hseqA : ∀ u, D.sequential P x ω u =
            P.action D (D.system.seqState (P.action D) x ω u) (ω u) := fun u => rfl
        have hprocS : ∀ γ m u,
            D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) γ m (u+1) =
            D.transition (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) γ m u)
              (D.process P x ω own γ m u) (ω u) := fun _ _ _ => rfl
        have hprocA : ∀ γ m u, D.process P x ω own γ m u =
            (if own (D.retailer (ω u)) = m then
              P.action D (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) γ m u) (ω u)
            else if D.Feasible (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) γ m u)
                (ω u) (γ u) then γ u else (0, 0)) := fun _ _ _ => rfl
        have hsweep : ∀ γ u, D.sweep P x ω own γ u =
            P.action D (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) γ
              (own (D.retailer (ω u))) u) (ω u) := by
          intro γ u
          show (if own (D.retailer (ω u)) = own (D.retailer (ω u)) then _ else _) = _
          rw [if_pos rfl]
        have hπ1 : ∀ y w, 0 ≤ (P.action D y w).1 := by
          intro y w
          show 0 ≤ (if y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w ≤ P.s then
            P.S - max (y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w) 0 else 0)
          split_ifs with h
          · have : max (y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w) 0 ≤ P.s :=
              max_le h hs0
            linarith
          · exact le_rfl
        have hmono : ∀ y y' w, y.warehouse ≤ y'.warehouse → (P.action D y w).2 = (P.action D y' w).2 →
            (P.action D y' w).1 ≤ (P.action D y w).1 := by
          intro y y' w hW h2
          change P.request (D.retailer w) (y.retailer (D.retailer w)) w =
            P.request (D.retailer w) (y'.retailer (D.retailer w)) w at h2
          show (if y'.warehouse - P.request (D.retailer w) (y'.retailer (D.retailer w)) w ≤ P.s then
            P.S - max (y'.warehouse - P.request (D.retailer w) (y'.retailer (D.retailer w)) w) 0 else 0) ≤
            (if y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w ≤ P.s then
            P.S - max (y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w) 0 else 0)
          rw [← h2]
          generalize P.request (D.retailer w) (y.retailer (D.retailer w)) w = q
          split_ifs with h3 h4 h4
          · have := max_le_max_right 0 (show y.warehouse - q ≤ y'.warehouse - q by linarith)
            linarith
          · exfalso; linarith
          · have : max (y.warehouse - q) 0 ≤ P.s := max_le h4 hs0
            linarith
          · exact le_rfl
        have hfeasV : ∀ y w, D.Valid y →
            D.Feasible y w (P.action D y w) ∧ D.Valid (D.transition y (P.action D y w) w) := by
          intro y w hv
          obtain ⟨hvW, hvr⟩ := hv
          obtain ⟨hq0, hqc⟩ := hreq (D.retailer w) (y.retailer (D.retailer w)) w rfl (hvr _)
          have hW : max (y.warehouse - (P.action D y w).2) 0 + (P.action D y w).1 ≤ D.warehouseCap := by
            show max (y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w) 0 +
              (if y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w ≤ P.s then
              P.S - max (y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w) 0 else 0)
                ≤ D.warehouseCap
            split_ifs with h
            · linarith
            · have : max (y.warehouse - P.request (D.retailer w) (y.retailer (D.retailer w)) w) 0
                  ≤ D.warehouseCap := max_le (by linarith) (by linarith)
              linarith
          refine ⟨Or.inr ⟨hπ1 y w, hq0, hqc, hW⟩, hW, ?_⟩
          intro n
          show (if n = D.retailer w then
            max (y.retailer n - D.demand w) 0 + min (P.request (D.retailer w) (y.retailer (D.retailer w)) w)
              y.warehouse else y.retailer n) ≤ D.retailerCap n
          split_ifs with h
          · subst h
            have := min_le_left (P.request (D.retailer w) (y.retailer (D.retailer w)) w) y.warehouse
            linarith
          · exact hvr n
        have hvalid : ∀ u, D.Valid (D.system.seqState (P.action D) x ω u) := by
          intro u
          induction u with
          | zero => exact hx
          | succ u ih => rw [hseqS, hseqA]; exact (hfeasV _ _ ih).2
        have hG : ∀ γ : ℕ → Action, ∀ K, (∀ u, u < K → γ u = D.sequential P x ω u) → ∀ m u, u ≤ K →
            D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) γ m u =
              D.system.seqState (P.action D) x ω u := by
          intro γ K hγ m u
          induction u with
          | zero => intro _; rfl
          | succ u ih =>
            intro hu
            have hs := ih (by omega)
            have hact : D.process P x ω own γ m u = D.sequential P x ω u := by
              rw [hprocA, hs]
              split_ifs with h1 h2
              · rfl
              · exact hγ u (by omega)
              · exfalso; apply h2; rw [hγ u (by omega)]; exact (hfeasV _ _ (hvalid u)).1
            rw [hprocS, hseqS, hact, hs]
        have hsweepG : ∀ γ : ℕ → Action, ∀ K, (∀ u, u < K → γ u = D.sequential P x ω u) → ∀ u, u ≤ K →
            D.sweep P x ω own γ u = D.sequential P x ω u := by
          intro γ K hγ u hu
          rw [hsweep, hG γ K hγ _ u hu]
          rfl
        have hβS : ∀ m u, u ≤ t₁ →
            D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) β m u =
              D.system.seqState (P.action D) x ω u := by
          intro m u
          induction u with
          | zero => intro _; rfl
          | succ u ih =>
            intro hu
            have hact : D.process P x ω own β m u = D.sequential P x ω u :=
              Prod.ext (hprefix m u (by omega)) (hlocal m u (by omega))
            rw [hprocS, hseqS, hact, ih (by omega)]
        have hτT : D.nextReplenishment P x ω T t₁ ≤ T := by
          unfold Model.nextReplenishment
          exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
        have hτle : ∀ v, v ≤ T → t₁ + 1 ≤ v → 0 < (Model.sourceAction (D.sequential P x ω) v).1 →
            D.nextReplenishment P x ω T t₁ ≤ v := by
          intro v hvT hv1 hvpos
          unfold Model.nextReplenishment
          apply Finset.min'_le
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          exact Or.inr ⟨⟨hv1, hvT⟩, hvpos⟩
        have hzero : ∀ u, t₁ ≤ u → u + 1 < D.nextReplenishment P x ω T t₁ →
            (D.sequential P x ω u).1 = 0 := by
          intro u hu1 hu2
          by_contra h
          have hpos : 0 < (D.sequential P x ω u).1 :=
            lt_of_le_of_ne (by rw [hseqA]; exact hπ1 _ _) (Ne.symm h)
          have := hτle (u+1) (by omega) (by omega) (by
            unfold Model.sourceAction
            rw [if_neg (by omega)]
            simpa using hpos)
          omega
        have hβW : ∀ m u, t₁ ≤ u → u < D.nextReplenishment P x ω T t₁ →
            (D.system.seqState (P.action D) x ω u).warehouse ≤
              (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) β m u).warehouse := by
          intro m u hu
          induction u, hu using Nat.le_induction with
          | base => intro _; rw [hβS m t₁ le_rfl]
          | succ u hu ih =>
            intro hu2
            have ih' := ih (by omega)
            rw [hprocS, hseqS]
            have hnn : 0 ≤ (D.process P x ω own β m u).1 := by
              rw [hprocA]
              split_ifs with h1 h2
              · exact hπ1 _ _
              · rcases h2 with h | h
                · rw [h]
                · exact h.1
              · exact le_rfl
            have h2 := hlocal m u (by omega)
            have h0 := hzero u hu (by omega)
            show max (_ - (D.sequential P x ω u).2) 0 + (D.sequential P x ω u).1 ≤
              max (_ - (D.process P x ω own β m u).2) 0 + (D.process P x ω own β m u).1
            rw [h2, h0]
            have := max_le_max_right (0:ℝ) (show (D.system.seqState (P.action D) x ω u).warehouse -
              (D.sequential P x ω u).2 ≤ (D.system.procState (P.action D) x ω
                (fun t => own (D.retailer (ω t))) β m u).warehouse - (D.sequential P x ω u).2 by linarith)
            linarith
        have hαseq : ∀ u, u + 1 < D.nextReplenishment P x ω T t₁ → α u = D.sequential P x ω u := by
          intro u hu
          have hα : α u = D.process P x ω own β (own (D.retailer (ω u))) u := rfl
          rw [hα]
          by_cases hut : u < t₁
          · exact Prod.ext (hprefix _ u hut) (hlocal _ u (by omega))
          · refine Prod.ext ?_ (hlocal _ u (by omega))
            rw [hzero u (by omega) hu]
            have hown : D.process P x ω own β (own (D.retailer (ω u))) u =
                P.action D (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) β
                  (own (D.retailer (ω u))) u) (ω u) := by
              rw [hprocA, if_pos rfl]
            have h2 := hlocal (own (D.retailer (ω u))) u (by omega)
            rw [hown] at h2 ⊢
            rw [hseqA] at h2
            have hle := hmono _ _ (ω u) (hβW (own (D.retailer (ω u))) u (by omega) (by omega)) h2.symm
            have h0 := hzero u (by omega) hu
            rw [hseqA] at h0
            have := hπ1 (D.system.procState (P.action D) x ω (fun t => own (D.retailer (ω t))) β
                  (own (D.retailer (ω u))) u) (ω u)
            linarith
        have hα' : ∀ u, u ≤ D.nextReplenishment P x ω T t₁ - 1 → α' u = D.sequential P x ω u :=
          fun u hu => hsweepG α _ (fun v hv => hαseq v (by omega)) u hu
        have hα'' : ∀ u, u ≤ D.nextReplenishment P x ω T t₁ - 1 → α'' u = D.sequential P x ω u :=
          fun u hu => hsweepG α' _ (fun v hv => hα' v (by omega)) u hu
        unfold Model.sourceAction
        rw [if_neg (by omega), if_neg (by omega), hα'' (t-1) (by omega)]
