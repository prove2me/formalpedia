-- Prove2me | solution 1 for FrictionAuction.theorem_3_1_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:30.820723+00:00
-- url     : https://prove2.me/submissions/385c607d-2837-4033-9e7c-748086369384

import Theorems.hex_c8.hex_71.Thm_FrictionAuction_theorem_4_4
import Theorems.hex_6c.hex_12.Thm_FrictionAuction_theorem_4_3
import Theorems.hex_5f.hex_2d.Thm_FrictionAuction_proposition_5_1
import Theorems.hex_a0.hex_4a.Thm_FrictionAuction_proposition_4_2
open FrictionAuction Finset
open Filter

private lemma unboundedPayment (q : ℝ → ℝ) (hin : StrictMonoOn q (Set.Ici 0))
    (hpl : IsPiecewiseLinear q) : Tendsto q atTop atTop := by
  obtain ⟨K,b,a,c,b0,hm,H⟩ := hpl
  let k := Fin.last K
  have hlast (t) (ht : b k ≤ t) : q t = a k * t + c k := H k t ht (fun h => by simp [k] at h)
  have hb : 0 ≤ b k := b0 ▸ hm.monotone (Fin.zero_le k)
  have h := hin hb (show b k + 1 ∈ Set.Ici 0 by exact add_nonneg hb zero_le_one) (by linarith : b k < b k + 1)
  rw [hlast _ le_rfl,hlast _ (by linarith)] at h
  have ha : 0 < a k := by linarith
  apply (tendsto_atTop_add_const_right atTop (c k) (tendsto_id.const_mul_atTop ha)).congr'
  filter_upwards [eventually_ge_atTop (b k)] with t ht
  exact (hlast _ ht).symm

private lemma req_spec {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (i : N) (S : Finset M) :
    (∃ x ∈ demand mk i p, req mk i S p = setSum x S) ∧
      ∀ x ∈ demand mk i p, req mk i S p ≤ setSum x S := by
  classical
  have hb (x : M → ℤ) : x ∈ boxFin mk.s ↔ x ∈ box mk.s := by simp [boxFin,FrictionAuction.box,Fintype.mem_piFinset]
  have h0 : (boxFin mk.s).Nonempty := ⟨0,(hb _).2 fun j => ⟨le_rfl,mk.s_nonneg j⟩⟩
  obtain ⟨x,hx,hm⟩ := (boxFin mk.s).exists_max_image (fun x => utility mk i x p) h0
  have hx' : x ∈ demand mk i p := ⟨(hb _).1 hx, fun y hy => hm y ((hb _).2 hy)⟩
  let F := (boxFin mk.s).filter (fun x => x ∈ demand mk i p)
  have hF (y) : y ∈ F ↔ y ∈ demand mk i p := by
    simp only [F,mem_filter,hb,and_iff_right_iff_imp]
    exact fun h => h.1
  have hn : F.Nonempty := ⟨x,(hF _).2 hx'⟩
  have he : req mk i S p = F.inf' hn (fun y => setSum y S) := dif_pos hn
  rw [he]
  obtain ⟨y,hy,hy'⟩ := F.exists_mem_eq_inf' hn (fun y => setSum y S)
  exact ⟨⟨y,(hF _).1 hy,hy'⟩,fun z hz => F.inf'_le _ ((hF _).2 hz)⟩

private lemma stepBdd {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p d : M → ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d) (hn : (posSupp d).Nonempty) :
    BddAbove (stepSet mk p d) := by
  classical
  have high (i : N) (j : M) : ∀ᶠ e : ℝ in atTop, j ∈ posSupp d →
      mk.v i mk.s < mk.q i j ((p + e • d) j) := by
    by_cases hj : j ∈ posSupp d
    · have hpos : 0 < d j := (mem_filter.mp hj).2
      have ht : Tendsto (fun e : ℝ => p j + e * d j) atTop atTop :=
        tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hpos)
      have h := ((unboundedPayment _ (mk.q_strictMono i j) (mk.q_pl i j)).comp ht).eventually_gt_atTop (mk.v i mk.s)
      exact h.mono fun e he _ => he
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hall := eventually_all.mpr (fun i => eventually_all.mpr (high i))
  obtain ⟨e,he0,he⟩ := ((eventually_ge_atTop (0:ℝ)).and hall).exists
  let r := p + e • d
  have hq (i : N) (j : M) : 0 ≤ mk.q i j (r j) := by
    have hr : 0 ≤ r j := add_nonneg (hp j) (mul_nonneg he0 (hd j))
    exact (mk.q_zero i j) ▸ (mk.q_strictMono i j).monotoneOn (by exact (le_refl (0:ℝ))) hr hr
  have hz (i : N) (x) (hx : x ∈ demand mk i r) (j) (hj : j ∈ posSupp d) : x j = 0 := by
    have hxj := (hx.1 j).1
    by_contra h
    have hone : (1:ℝ) ≤ x j := by exact_mod_cast (show (1:ℤ) ≤ x j by omega)
    have hc := single_le_sum (s := univ) (f := fun j => mk.q i j (r j) * (x j : ℝ))
      (fun k _ => mul_nonneg (hq i k) (by exact_mod_cast (hx.1 k).1)) (mem_univ j)
    have hv := mk.v_mono i _ hx.1 mk.s (fun k => ⟨mk.s_nonneg k,le_rfl⟩) (fun k => (hx.1 k).2)
    have hu := hx.2 0 (fun k => ⟨le_rfl,mk.s_nonneg k⟩)
    simp [utility,mk.v_zero] at hu
    linarith [he i j hj, mul_le_mul_of_nonneg_left hone (hq i j)]
  have hreq i : req mk i (posSupp d) r = 0 := by
    obtain ⟨x,hx,hit⟩ := (req_spec mk r i _).1
    exact hit.trans (sum_eq_zero fun j hj => hz i x hx j hj)
  have hemp i : req mk i ∅ r = 0 := by
    obtain ⟨x,_,hit⟩ := (req_spec mk r i ∅).1
    simpa [setSum] using hit
  refine ⟨e,fun lam hlam => ?_⟩
  by_contra! h
  have hm := hlam.2 e he0 h
  have hle : overDemand mk (posSupp d) r ≤ overDemand mk ∅ r := by
    simp [overDemand,hreq,hemp,setSum,sum_nonneg (fun j (_ : j ∈ posSupp d) => mk.s_nonneg j)]
  have hsub := hm.2 ∅ (fun B => (hm.1 B).trans hle)
  exact hn.ne_empty (Finset.subset_empty.mp hsub)

/-- existence of the minimal maximally over-demanded set, via Algorithm 2 (Theorems 4.3, 4.4) -/
private lemma existsXs {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (hp : 0 ≤ p) : ∃ Xs : Finset M, IsMinMaxOverDemanded mk p Xs := by
  classical
  obtain ⟨z,hz,_⟩ := (theorem_4_3 mk p hp).2
  let X := univ.filter (fun j => (ofLex (z j)).1 = 1)
  let d := fun j => if j ∈ X then Real.exp (ofLex (z j)).2 else 0
  have ho : IsAlg2Output mk p X d := ⟨z,hz,rfl,fun _ => rfl⟩
  have hl := theorem_4_4 mk p hp _ _ ho
  obtain ⟨δ,hδ,H⟩ := hl.2
  exact ⟨_, by simpa using H 0 le_rfl hδ⟩

private lemma posSupp_dir {M : Type} [Fintype M] [DecidableEq M] (β : M → ℝ) (hβ : ∀ j, 0 < β j)
    (Xs : Finset M) : posSupp (fun j => if j ∈ Xs then 1 / β j else 0) = Xs := by
  ext j; by_cases h : j ∈ Xs <;> simp [posSupp, h, hβ j]

private lemma minmax_unique {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (p : M → ℝ) (X Y : Finset M) (hX : IsMinMaxOverDemanded mk p X) (hY : IsMinMaxOverDemanded mk p Y) :
    X = Y := le_antisymm (hX.2 Y hY.1) (hY.2 X hX.1)

theorem solution {N M : Type} [Fintype N] [Fintype M] [DecidableEq M] (mk : Market N M)
    (α : N → ℝ) (β : M → ℝ) (hA : Assumption41 mk α β) :
    ∃ (T : ℕ) (P D : ℕ → M → ℝ), IsRun mk T P D ∧
      ∀ t < T, ∃ Xs : Finset M, IsMinMaxOverDemanded mk (P t) Xs ∧
        D t = fun j => if j ∈ Xs then 1 / β j else 0 := by
  classical
  let dir : Finset M → M → ℝ := fun Xs j => if j ∈ Xs then 1 / β j else 0
  have hdir0 (Xs : Finset M) : 0 ≤ dir Xs := fun j => by
    by_cases h : j ∈ Xs <;> simp [dir, h, (hA.2.1 j).le]
  have hsupp (Xs : Finset M) : posSupp (dir Xs) = Xs := posSupp_dir β hA.2.1 Xs
  let Price := {p : M → ℝ // 0 ≤ p}
  have next (p : Price) : ∃ (r : Price) (Xs : Finset M), IsMinMaxOverDemanded mk p Xs ∧
      (¬ IsMinMaxOverDemanded mk p ∅ → IsIteration mk p (dir Xs) r) := by
    obtain ⟨Xs,hXs⟩ := existsXs mk p p.property
    have hl : LSC mk p (dir Xs) := proposition_4_2 mk α β hA p p.property Xs hXs
    by_cases stop : IsMinMaxOverDemanded mk p ∅
    · exact ⟨p,Xs,hXs,fun h => (h stop).elim⟩
    have hn : (posSupp (dir Xs)).Nonempty := by
      rw [hsupp]
      apply nonempty_iff_ne_empty.mpr
      intro hem
      exact stop (hem ▸ hXs)
    have h0 : 0 ∈ stepSet mk p (dir Xs) := ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
    have hc := isLUB_csSup ⟨0,h0⟩ (stepBdd mk p (dir Xs) p.property hl.1 hn)
    have hc0 := hc.1 h0
    exact ⟨⟨p.val + sSup (stepSet mk p (dir Xs)) • dir Xs,fun j => add_nonneg (p.property j)
      (mul_nonneg hc0 (hl.1 j))⟩,Xs,hXs,fun _ => ⟨hl,hn,_,hc,rfl⟩⟩
  choose R Xsel H using next
  let seq := fun t : ℕ => Nat.rec (motive := fun _ => Price) ⟨0,le_rfl⟩ (fun _ p => R p) t
  let P := fun t => (seq t).val
  let D := fun t => dir (Xsel (seq t))
  have hX (t) : IsMinMaxOverDemanded mk (P t) (Xsel (seq t)) := (H _).1
  have hit (t) : ¬ IsMinMaxOverDemanded mk (P t) ∅ → IsIteration mk (P t) (D t) (P (t+1)) :=
    (H _).2
  have hPnn (t) : 0 ≤ P t := (seq t).property
  -- every iteration ends with event (a)
  have evA (t) (ht : IsIteration mk (P t) (D t) (P (t+1))) : EndsWithEventA mk P D t := by
    intro hb
    obtain ⟨_, _, c, hc, hP⟩ := ht
    set Xs := Xsel (seq t)
    have hsD : posSupp (D t) = Xs := hsupp Xs
    rw [hsD] at hb
    have hl' : LSC mk (P (t+1)) (dir Xs) := proposition_4_2 mk α β hA _ (hPnn (t+1)) Xs hb
    obtain ⟨δ,hδ,Hδ⟩ := hl'.2
    have hmem : c + δ / 2 ∈ stepSet mk (P t) (D t) := by
      refine ⟨?_, fun lam' h0 hlt => ?_⟩
      · have : 0 ≤ c := hc.1 ⟨le_rfl,fun _ a b => (b.not_ge a).elim⟩
        linarith
      · by_cases hlc : lam' < c
        · -- some element of the step set exceeds lam'
          by_contra hno
          have hub : lam' ∈ upperBounds (stepSet mk (P t) (D t)) := by
            intro l hl
            by_contra hgt
            push Not at hgt
            exact hno (hl.2 lam' h0 hgt)
          exact absurd (hc.2 hub) (not_le.mpr hlc)
        · push Not at hlc
          have := Hδ (lam' - c) (by linarith) (by linarith)
          rw [hsD]
          have he : P t + lam' • D t = P (t+1) + (lam' - c) • dir Xs := by
            rw [hP]; ext j; simp [D, Xs, sub_smul]
          rw [he]; rwa [hsupp] at this
    have := hc.1 hmem
    linarith
  have reaches : ∃ t, IsMinMaxOverDemanded mk (P t) ∅ := by
    by_contra! never
    have partialRun (T) : IsPartialRun mk T P D := ⟨rfl,fun t _ => hit t (never t)⟩
    set B := (∑ j, mk.s j) * ((Fintype.card M : ℤ) + 1) * (Fintype.card N : ℤ)
    have hB : 0 ≤ B := by
      have : 0 ≤ ∑ j, mk.s j := sum_nonneg fun j _ => mk.s_nonneg j
      positivity
    have h1 := proposition_5_1 mk (B.toNat + 1) P D (partialRun _)
    have hall : (Finset.range (B.toNat + 1)).filter (fun t => EndsWithEventA mk P D t) =
        Finset.range (B.toNat + 1) := by
      apply Finset.filter_true_of_mem
      intro t _
      exact evA t (hit t (never t))
    rw [hall, Finset.card_range] at h1
    push_cast at h1
    have := Int.toNat_of_nonneg hB
    omega
  exact ⟨Nat.find reaches,P,D,⟨⟨rfl,fun t ht => hit t (Nat.find_min reaches ht)⟩,
    Nat.find_spec reaches⟩,fun t _ => ⟨Xsel (seq t), hX t, rfl⟩⟩
