-- Prove2me | solution 1 for GeneralAgentsPO.theorem4_width_two_delta_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:41:03.480487+00:00
-- url     : https://prove2.me/submissions/b3fcc9f9-ad1b-420b-8273-fd98d59cd800

import Mathlib
import Definitions.hex_d1.hex_8c.Def_GeneralAgentsPO_Basic

open GeneralAgentsWorldModels

namespace GeneralAgentsPO

theorem _root_.solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [DecidableEq A] (hA : 2 ≤ Fintype.card A) (s s' : S) (a : A) (δ : ℝ) (hδ : δ < 1 / 2) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∃ est : GCStochPolicy S S A → ℝ, ∀ M : CMP S A, M.IsCommunicating →
      ∀ π : GCStochPolicy S S A, (∀ ψ, (π ψ).IsDeterministic) →
        IsDeltaOptimal M δ (PsiDepthWidth (6 * n + 1) 2) π →
          |est π - M.P s a s'| ≤ C * Real.log n / n := by
  classical
  obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hA a
  let pad (q : SeqGoal S A) (m : ℕ) := q ++ List.replicate m (⟨opNow, Set.univ⟩ : SubGoal S A)
  have append_sat (τ : ℕ → S × A) (q : SeqGoal S A) (m t : ℕ) :
      seqSat τ (pad q m) t ↔ seqSat τ q t := by
    unfold pad
    induction q generalizing t with
    | nil =>
      simp only [List.nil_append, seqSat]
      induction m with
      | zero => trivial
      | succ m ih => simpa [List.replicate_succ, seqSat] using ih
    | cons g q ih =>
      simp only [List.cons_append, seqSat]
      split <;> simp_all [ih]
  have member (q₁ q₂ : SeqGoal S A) (d : ℕ) (h₁ : q₁.length ≤ d) (h₂ : q₂.length ≤ d) :
      [pad q₁ (d-q₁.length), pad q₂ (d-q₂.length)] ∈ PsiDepthWidth d 2 := by
    have e₁ : q₁.length + (d - q₁.length) = d := by omega
    have e₂ : q₂.length + (d - q₂.length) = d := by omega
    simp [PsiDepthWidth, goalWidth, goalDepth, pad, e₁, e₂]
  have interior (p : ℝ) (n : ℕ) (hc : 1-(n:ℝ)*p ≤ p) :
      1/((n:ℝ)+1) ≤ p := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hc]
  let force (π : StochPolicy S A) (c : A) : StochPolicy S A := {
    act := fun h x d => if h = [] then (if d = c then 1 else 0) else π.act h x d
    nonneg := by
      intros
      split
      · split <;> norm_num
      · apply π.nonneg
    sum_one := by intro h x; by_cases hh : h = [] <;> simp [hh, π.sum_one] }
  have factor (M : CMP S A) (π : StochPolicy S A) (c d : A) (hd : d ≠ c)
      (g : CompGoal S A) (req : ∀ τ, compSat g τ → (τ 0).2 = c) :
      goalProb M π g s = π.act [] s c * goalProb M (force π c) g s := by
    unfold goalProb
    rw [Real.mul_iSup_of_nonneg (π.nonneg ..)]
    congr 1
    funext t
    unfold probUpTo
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases dec : Decides g (List.ofFn u)
    · simp only [if_pos dec]
      cases t with
      | zero =>
        exact (hd (req (fun _ => (s,d)) (dec _ (by simp)))).elim
      | succ t =>
        let τ (j : ℕ) := if h : j < t+1 then u ⟨j,h⟩ else (s,d)
        have sat := dec τ (by
          intro i hi
          have hi' : i < t+1 := by simpa only [List.length_ofFn] using hi
          simp only [τ,dif_pos hi',List.getElem_ofFn])
        have hc : (u 0).2 = c := by simpa [τ] using req τ sat
        unfold prefixProb
        by_cases hx : (u 0).1 = s
        · have init : ∀ h : 0 < t+1, (u ⟨0,h⟩).1 = s := fun _ => hx
          simp only [if_pos init,one_mul,Fin.prod_univ_succ]
          have head : histBefore u 0 = [] := by simp [histBefore]
          have tail (i : Fin t) : histBefore u i.succ ≠ [] := by
            intro he
            have := congrArg List.length he
            simp [histBefore] at this
          simp only [force,head,if_pos rfl,hc,hx,tail,if_false,if_true,one_mul]
          ring
        · have init : ¬ ∀ h : 0 < t+1, (u ⟨0,h⟩).1 = s := fun hh => hx (hh (by omega))
          simp only [if_neg init,zero_mul,mul_zero]
    · simp [dec]

  let branch (c : A) (e : Bool) (k : ℕ) := trialSeq c s a s' (List.ofFn (fun _ : Fin k => e))
  let value (p : ℝ) (e : Bool) (k : ℕ) := (if e then p else 1-p)^k
  have evaluate (M : CMP S A) (hM : M.IsCommunicating) (s₀ : S) (b : A) (n : ℕ) :
      (∀ (g h : CompGoal S A), IsIncompatible g h → ∀ π : StochPolicy S A,
        goalProb M π (g ++ h) s₀ = goalProb M π g s₀ + goalProb M π h s₀) ∧
      ∃ μ : StochPolicy S A, ∀ e : Bool,
        goalProb M μ [branch b e n] s₀ = value (M.P s a s') e n ∧
        ∀ π, goalProb M π [branch b e n] s₀ ≤ value (M.P s a s') e n := by
    letI : Nonempty A := ⟨a⟩
    let πstar : StochPolicy S A := {
      act := fun h _ c => if h = [] then (if c = b then 1 else 0) else 1 / Fintype.card A
      nonneg := by
        intros
        split
        · split <;> norm_num
        · positivity
      sum_one := by
        intro h x
        by_cases hh : h = [] <;> simp [hh, Fintype.card_ne_zero] }
    let K (f : S → ℝ) (x : S) :=
      (∑ c : A, ∑ y : S, M.P x c y *
        (if (x,c) = (s,a) then 0 else f y)) / Fintype.card A
    have Kfixed (f : S → ℝ) (hf : ∀ x, 0 ≤ f x) (he : ∀ x, K f x = f x) :
        ∀ x, f x = 0 := by
      obtain ⟨z, _, hz⟩ := Finset.exists_max_image Finset.univ f ⟨s, Finset.mem_univ _⟩
      have mx (x : S) := hz x (Finset.mem_univ x)
      have deficit (x : S) (hx : f x = f z) (c : A) (y : S) :
          M.P x c y * (f z - (if (x,c) = (s,a) then 0 else f y)) = 0 := by
        let d (c : A) (y : S) := M.P x c y * (f z - (if (x,c) = (s,a) then 0 else f y))
        have pos (c : A) (y : S) : 0 ≤ d c y := by
          apply mul_nonneg (M.nonneg ..) (sub_nonneg.mpr ?_)
          split <;> first | exact hf _ | exact mx _
        have hsum : (∑ c : A, ∑ y : S, d c y) = 0 := by
          simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, M.sum_one, one_mul,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have h := he x
          change _ / (Fintype.card A : ℝ) = f x at h
          have hh := (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card A : ℝ) ≠ 0)).mp h
          rw [hx] at hh
          linarith
        exact le_antisymm ((Finset.single_le_sum (fun i _ => pos c i) (Finset.mem_univ y)).trans
          ((Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => pos i j))
            (Finset.mem_univ c)).trans hsum.le)) (pos c y)
      have atS : f s = f z := by
        by_cases h : z = s
        · rw [h]
        have path := hM z s h
        have propagate (x y : S) (edge : ∃ c, 0 < M.P x c y) (hx : f x = f z) : f y = f z := by
          obtain ⟨c,hc⟩ := edge
          have hh := (mul_eq_zero.mp (deficit x hx c y)).resolve_left hc.ne'
          split at hh
          · linarith [hf y, mx y]
          · linarith
        have along (y : S) (hp : Relation.TransGen (fun x y => ∃ c, 0 < M.P x c y) z y) : f y = f z := by
          induction hp with
          | single edge => exact propagate _ _ edge rfl
          | tail _ edge ih => exact propagate _ _ edge ih
        exact along s path
      have row := M.sum_one s a
      by_contra! h
      obtain ⟨x,hx⟩ := h
      have hp : 0 < f z := lt_of_lt_of_le (lt_of_le_of_ne (hf x) (Ne.symm hx)) (mx x)
      have zero (y : S) : M.P s a y = 0 := by
        simpa [hp.ne'] using deficit s atS a y
      simp [zero] at row
    let cut {n m : ℕ} (hm : n ≤ m) (v : Fin m → S × A) (i : Fin n) := v (Fin.castLE hm i)
    have step (π : StochPolicy S A) (s : S) (n : ℕ) (v : Fin (n+1) → S × A) :
        prefixProb M π s v = prefixProb M π s (cut n.le_succ v) *
          ((if hn : 0 < n then M.P (v ⟨n-1,by omega⟩).1 (v ⟨n-1,by omega⟩).2
              (v (Fin.last n)).1 else if (v (Fin.last n)).1 = s then 1 else 0) *
            π.act (List.ofFn (cut n.le_succ v)) (v (Fin.last n)).1 (v (Fin.last n)).2) := by
      cases n with
      | zero =>
        simp [prefixProb, histBefore, Fin.last_zero, cut, Fin.prod_univ_one, mul_comm]
      | succ k =>
        let w := cut (Nat.le_succ (k+1)) v
        have transEq :
            (∏ i : Fin (k+1), M.P (v i.castSucc).1 (v i.castSucc).2 (v ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩).1) =
            (∏ i : Fin (k+1), if hi : i.val+1 < k+1 then
              M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1) *
              M.P (v ⟨k,by omega⟩).1 (v ⟨k,by omega⟩).2 (v (Fin.last (k+1))).1 := by
          rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1) =>
            if hi : i.val+1 < k+1 then M.P (w i).1 (w i).2 (w ⟨i.val+1,hi⟩).1 else 1)]
          simp only [Fin.val_last, lt_irrefl, dite_false, mul_one]
          congr 1
          apply Finset.prod_congr rfl
          intro i _
          rw [dif_pos (show i.castSucc.val+1 < k+1 by have := i.isLt; exact Nat.succ_lt_succ this)]
          rfl
        unfold prefixProb
        simp only [Finset.prod_mul_distrib]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun i : Fin (k+1+1) =>
          if hi : i.val+1 < k+1+1 then M.P (v i).1 (v i).2 (v ⟨i.val+1, hi⟩).1 else 1)]
        simp only [Fin.val_last, lt_irrefl, dite_false, mul_one, Fin.val_castSucc,
          Nat.succ_lt_succ_iff, Fin.is_lt, dite_true, Nat.zero_lt_succ, Nat.add_one_sub_one]
        simp only [Nat.succ_lt_succ_iff] at transEq
        rw [transEq]
        simp only [cut, w, histBefore, Fin.castLE, Fin.castSucc, Fin.cast]
        ac_rfl
    have mass (π : StochPolicy S A) (s : S) {n : ℕ} (u : Fin n → S × A) :
        (∑ x : S × A, prefixProb M π s (Fin.snoc u x)) = prefixProb M π s u := by
      have rest (x : S × A) : cut n.le_succ (Fin.snoc u x) = u := by
        funext i
        exact Fin.snoc_castSucc ..
      simp_rw [step π s n, rest, Fin.snoc_last]
      rw [← Finset.mul_sum]
      suffices hs : (∑ x : S × A, (if hn : 0 < n then M.P (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).1
          (((Fin.snoc u x : Fin (n+1) → S × A)) ⟨n-1,by omega⟩).2 x.1 else if x.1 = s then 1 else 0) *
          π.act (List.ofFn u) x.1 x.2) = 1 by rw [hs, mul_one]
      rw [Fintype.sum_prod_type]
      by_cases hn : 0 < n
      · have prv (x : S × A) : (Fin.snoc u x : Fin (n+1) → S × A) ⟨n-1,by omega⟩ = u ⟨n-1,by omega⟩ :=
          Fin.snoc_castSucc (α := fun _ : Fin (n+1) => S × A) x u ⟨n-1,by omega⟩
        simp_rw [dif_pos hn, prv, ← Finset.mul_sum, π.sum_one, mul_one]
        exact M.sum_one ..
      · simp [hn, ← Finset.mul_sum, π.sum_one]
    have pos (π : StochPolicy S A) (s : S) {n : ℕ} (v : Fin n → S × A) :
        0 ≤ prefixProb M π s v := by
      unfold prefixProb
      apply mul_nonneg
      · split <;> norm_num
      · apply Finset.prod_nonneg
        intro i _
        apply mul_nonneg (π.nonneg ..)
        split
        · apply M.nonneg
        · norm_num
    let E (π : StochPolicy S A) (s : S) {n : ℕ} (f : (Fin n → S × A) → ℝ) :=
      ∑ u, f u * prefixProb M π s u
    have liftE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
        (f : (Fin n → S × A) → ℝ) :
        E π s (fun v => f (cut hm v)) = E π s f := by
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m hm ih =>
        unfold E at ih ⊢
        rw [← (Fin.snocEquiv (fun _ : Fin (m+1) => S × A)).sum_comp, Fintype.sum_prod_type,
          Finset.sum_comm]
        have eq (u : Fin m → S × A) (x : S × A) :
            cut (Nat.le_succ_of_le hm) (Fin.snoc u x) = cut hm u := by
          funext i
          exact Fin.snoc_castSucc (α := fun _ : Fin (m+1) => S × A) x u (Fin.castLE hm i)
        change (∑ u : Fin m → S × A, ∑ x : S × A,
          f (cut _ (Fin.snoc u x)) * prefixProb M π s (Fin.snoc u x)) = _
        simp_rw [eq, ← Finset.mul_sum, mass]
        exact ih
    have compareE (π : StochPolicy S A) (s : S) {n m : ℕ} (hm : n ≤ m)
        (f : (Fin n → S × A) → ℝ) (g : (Fin m → S × A) → ℝ)
        (hle : ∀ v, f (cut hm v) ≤ g v) : E π s f ≤ E π s g := by
      rw [← liftE π s hm f]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hle v) (pos π s v)
    have additive (φ₁ φ₂ : CompGoal S A) (h : IsIncompatible φ₁ φ₂) (π : StochPolicy S A) :
        goalProb M π (φ₁ ++ φ₂) s₀ = goalProb M π φ₁ s₀ + goalProb M π φ₂ s₀ := by
      have hsat (τ : ℕ → S × A) :
          compSat (φ₁ ++ φ₂) τ ↔ compSat φ₁ τ ∨ compSat φ₂ τ := by
        simp only [compSat, List.mem_append]
        grind
      have extension {T : ℕ} (u : Fin T → S × A) (x : S × A) :
          ∃ τ : ℕ → S × A, ∀ i (hi : i < (List.ofFn u).length), τ i = (List.ofFn u)[i] := by
        refine ⟨fun i => if hi : i < T then u ⟨i, hi⟩ else x, ?_⟩
        intro i hi
        have hiT : i < T := by simpa using hi
        simp [hiT]
      have disjoint {T : ℕ} (u : Fin T → S × A) (x : S × A) :
          Decides φ₁ (List.ofFn u) → ¬ Decides φ₂ (List.ofFn u) := by
        obtain ⟨τ, hτ⟩ := extension u x
        exact fun h₁ h₂ => h τ (h₁ τ hτ) (h₂ τ hτ)
      have witness (τ : ℕ → S × A) (q : SeqGoal S A) (t : ℕ)
          (ht : seqSat τ q t) : ∃ N : ℕ, ∀ σ : ℕ → S × A,
            (∀ i < N, σ i = τ i) → seqSat σ q t := by
        induction q generalizing t with
        | nil => exact ⟨0, fun _ _ => trivial⟩
        | cons g q ih =>
          simp only [seqSat] at ht ⊢
          split at ht
          next he =>
            obtain ⟨N, hN⟩ := ih t ht.2
            refine ⟨max N (t+1), fun σ hs => ?_⟩
            rw [if_pos he]
            exact ⟨(hs t (by omega)).symm ▸ ht.1, hN σ (fun i hi => hs i (by omega))⟩
          next he =>
            simp only [if_neg he]
            split at ht
            next hn =>
              obtain ⟨N, hN⟩ := ih (t+1) ht.2
              refine ⟨max N (t+2), fun σ hs => ?_⟩
              rw [if_pos hn]
              exact ⟨(hs (t+1) (by omega)).symm ▸ ht.1, hN σ (fun i hi => hs i (by omega))⟩
            next hn =>
              obtain ⟨u, htu, avoid, hit, tail⟩ := ht
              obtain ⟨N, hN⟩ := ih u tail
              refine ⟨max N (u+1), fun σ hs => ?_⟩
              rw [if_neg hn]
              refine ⟨u, htu, ?_, (hs u (by omega)).symm ▸ hit, hN σ (fun i hi => hs i (by omega))⟩
              intro v hv hvu
              rw [hs v (by omega)]
              exact avoid v hv hvu
      have uniform_refinement (x : ℕ → S × A) (T : ℕ)
          (hx : ∀ τ ∈ PiNat.cylinder x T, compSat (φ₁ ++ φ₂) τ) :
          ∃ N, ∀ τ ∈ PiNat.cylinder x T,
            (∀ σ ∈ PiNat.cylinder τ N, compSat φ₁ σ) ∨
            (∀ σ ∈ PiNat.cylinder τ N, compSat φ₂ σ) := by
        letI : TopologicalSpace (S × A) := ⊥
        letI : DiscreteTopology (S × A) := discreteTopology_bot _
        let K := PiNat.cylinder x T
        have compact : IsCompact K := by
          apply IsClosed.isCompact
          change IsClosed (PiNat.cylinder x T)
          rw [PiNat.cylinder_eq_pi]
          exact isClosed_set_pi (fun _ _ => isClosed_singleton)
        have branch (ψ : CompGoal S A) (τ : ℕ → S × A) (hτ : compSat ψ τ) :
            ∃ N, ∀ σ ∈ PiNat.cylinder τ N, compSat ψ σ := by
          obtain ⟨q,hq,ht⟩ := hτ
          obtain ⟨N,hN⟩ := witness τ q 0 ht
          exact ⟨N, fun σ hσ => ⟨q,hq,hN σ hσ⟩⟩
        have localN (y : K) : ∃ N,
            (∀ σ ∈ PiNat.cylinder y.val N, compSat φ₁ σ) ∨
            (∀ σ ∈ PiNat.cylinder y.val N, compSat φ₂ σ) := by
          rcases (hsat _).mp (hx _ y.prop) with h₁ | h₂
          · obtain ⟨N,hN⟩ := branch _ _ h₁
            exact ⟨N, Or.inl hN⟩
          · obtain ⟨N,hN⟩ := branch _ _ h₂
            exact ⟨N, Or.inr hN⟩
        choose radius side using localN
        let U (y : K) := PiNat.cylinder y.val (radius y)
        obtain ⟨F,hF⟩ := compact.elim_finite_subcover U
          (fun y => PiNat.isOpen_cylinder (fun _ => S × A) _ _)
          (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩, PiNat.self_mem_cylinder _ _⟩)
        refine ⟨F.sup radius, fun τ hτ => ?_⟩
        obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hF hτ)
        obtain ⟨hyF,hyτ⟩ := Set.mem_iUnion.mp hy
        have inclusion : PiNat.cylinder τ (F.sup radius) ⊆ U y := by
          intro σ hσ i hi
          exact (hσ i (hi.trans_le (Finset.le_sup hyF))).trans (hyτ i hi)
        exact (side y).imp (fun h σ hσ => h σ (inclusion hσ)) (fun h σ hσ => h σ (inclusion hσ))
      have lower (π : StochPolicy S A) (s : S) (T : ℕ) :
          probUpTo M π φ₁ s T + probUpTo M π φ₂ s T ≤ probUpTo M π (φ₁ ++ φ₂) s T := by
        unfold probUpTo
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro u _
        have hn : 0 ≤ prefixProb M π s u := by
          unfold prefixProb
          apply mul_nonneg
          · split <;> norm_num
          · apply Finset.prod_nonneg
            intro i _
            apply mul_nonneg (π.nonneg ..)
            split
            · apply M.nonneg
            · norm_num
        have hd := disjoint u (s, a)
        have hu : Decides φ₁ (List.ofFn u) ∨ Decides φ₂ (List.ofFn u) →
            Decides (φ₁ ++ φ₂) (List.ofFn u) := by
          intro hg τ ht
          exact (hsat τ).2 (hg.imp (fun h => h τ ht) (fun h => h τ ht))
        by_cases h₁ : Decides φ₁ (List.ofFn u)
        · simp only [if_pos h₁, if_neg (hd h₁), if_pos (hu (Or.inl h₁)), add_zero, le_refl]
        · by_cases h₂ : Decides φ₂ (List.ofFn u)
          · simp only [if_neg h₁, if_pos h₂, if_pos (hu (Or.inr h₂)), zero_add, le_refl]
          · simp only [if_neg h₁, if_neg h₂, add_zero]
            split <;> first | exact hn | exact le_rfl
      let I (ψ : CompGoal S A) {n : ℕ} (v : Fin n → S × A) : ℝ :=
        if Decides ψ (List.ofFn v) then 1 else 0
      have asE (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
          probUpTo M π ψ s n = E π s (@I ψ n) := by
        simp [E, I, probUpTo, ite_mul]
      have bound (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
          probUpTo M π ψ s n ≤ 1 := by
        have heq := liftE π s (Nat.zero_le n) (fun _ => (1 : ℝ))
        rw [asE]
        calc
          _ ≤ E π s (fun _ : Fin n → S × A => (1 : ℝ)) := by
            apply compareE π s (le_refl n)
            intro v
            unfold I
            split <;> norm_num
          _ = _ := heq.trans (by simp [E, prefixProb])
      have dec (ψ : CompGoal S A) {n : ℕ} (v : Fin n → S × A) :
          Decides ψ (List.ofFn v) ↔ ∀ τ, (∀ i : Fin n, τ i = v i) → compSat ψ τ := by
        unfold Decides
        constructor
        · intro h τ ht
          apply h τ
          intro i hi
          simpa using ht ⟨i,by simpa using hi⟩
        · intro h τ ht
          apply h τ
          intro i
          simpa using ht i (by simpa using i.isLt)
      have mono (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) :
          Monotone (probUpTo M π ψ s) := by
        intro n m hm
        rw [asE, asE]
        apply compareE π s hm
        intro v
        have hd : Decides ψ (List.ofFn (cut hm v)) → Decides ψ (List.ofFn v) := by
          rw [dec, dec]
          exact fun h τ ht => h τ (fun i => ht (Fin.castLE hm i))
        by_cases hh : Decides ψ (List.ofFn (cut hm v))
        · simp [I, hh, hd hh]
        · simp only [I, if_neg hh]
          split <;> norm_num
      have below (π : StochPolicy S A) (s : S) (ψ : CompGoal S A) (n : ℕ) :
          probUpTo M π ψ s n ≤ goalProb M π ψ s :=
        le_ciSup (show BddAbove _ from ⟨1, Set.forall_mem_range.mpr (bound π s ψ)⟩) n
      have add (π : StochPolicy S A) (s : S) :
          goalProb M π (φ₁ ++ φ₂) s = goalProb M π φ₁ s + goalProb M π φ₂ s := by
        apply le_antisymm
        · apply ciSup_le
          intro n
          let rep (u : Fin n → S × A) (i : ℕ) :=
            if hi : i < n then u ⟨i,hi⟩ else (s,a)
          have localBound (u : Fin n → S × A) : ∃ N, Decides (φ₁ ++ φ₂) (List.ofFn u) →
              ∀ τ ∈ PiNat.cylinder (rep u) n,
                (∀ σ ∈ PiNat.cylinder τ N, compSat φ₁ σ) ∨
                (∀ σ ∈ PiNat.cylinder τ N, compSat φ₂ σ) := by
            by_cases hd : Decides (φ₁ ++ φ₂) (List.ofFn u)
            · obtain ⟨N,hN⟩ := uniform_refinement (rep u) n (by
                intro τ ht
                apply (dec _ _).mp hd τ
                intro i
                simpa [rep, i.isLt] using ht i i.isLt)
              exact ⟨N,fun _ => hN⟩
            · exact ⟨0,fun hh => (hd hh).elim⟩
          choose N hN using localBound
          let m := max n (Finset.univ.sup N)
          have hm : n ≤ m := le_max_left ..
          have side (v : Fin m → S × A) (hd : Decides (φ₁ ++ φ₂) (List.ofFn (cut hm v))) :
              Decides φ₁ (List.ofFn v) ∨ Decides φ₂ (List.ofFn v) := by
            let τ (i : ℕ) := if hi : i < m then v ⟨i,hi⟩ else (s,a)
            let u := cut hm v
            have ht : τ ∈ PiNat.cylinder (rep u) n := by
              intro i hi
              simp [τ,rep,hi,hi.trans_le hm,u,cut]
            have hNm : N u ≤ m := (Finset.le_sup (f := N) (Finset.mem_univ u)).trans (le_max_right ..)
            have toD (ψ : CompGoal S A) (hh : ∀ σ ∈ PiNat.cylinder τ (N u), compSat ψ σ) :
                Decides ψ (List.ofFn v) := by
              apply (dec _ _).mpr
              intro σ hσ
              apply hh
              intro i hi
              simpa [τ, hi.trans_le hNm] using hσ ⟨i,hi.trans_le hNm⟩
            exact (hN u hd τ ht).imp (toD _) (toD _)
          calc
            _ ≤ E π s (fun v : Fin m → S × A => I φ₁ v + I φ₂ v) := by
              rw [asE]
              apply compareE π s hm
              intro v
              have := side v
              unfold I
              split_ifs <;> norm_num <;> tauto
            _ = probUpTo M π φ₁ s m + probUpTo M π φ₂ s m := by
              simp only [asE, E, add_mul, Finset.sum_add_distrib]
            _ ≤ _ := add_le_add (below π s φ₁ m) (below π s φ₂ m)
        · apply le_of_sub_nonneg
          suffices h₁ : goalProb M π φ₁ s ≤ goalProb M π (φ₁ ++ φ₂) s - goalProb M π φ₂ s by linarith
          apply ciSup_le
          intro n
          suffices h₂ : goalProb M π φ₂ s ≤ goalProb M π (φ₁ ++ φ₂) s - probUpTo M π φ₁ s n by linarith
          apply ciSup_le
          intro m
          have hnm := add_le_add (mono π s φ₁ (le_max_left n m)) (mono π s φ₂ (le_max_right n m))
          linarith [lower π s (max n m), below π s (φ₁ ++ φ₂) (max n m)]
      exact add π s₀
    refine ⟨additive, πstar, ?_⟩
    let word (w : Fin n → Bool) := trialSeq b s a s' (List.ofFn w)
    let val (r : ℕ) := M.P s a s' ^ r * (1 - M.P s a s') ^ (n-r)
    suffices H : (∀ w, goalProb M πstar [word w] s₀ = val (onesCount w)) ∧
        (∀ (π : StochPolicy S A) w, goalProb M π [word w] s₀ ≤ val (onesCount w)) by
      intro e
      have he : val (onesCount (fun _ : Fin n => e)) = value (M.P s a s') e n := by
        cases e <;> simp [onesCount, val, value]
      exact ⟨(H.1 _).trans he, fun π => (H.2 π _).trans_eq he⟩
    let shift (π : StochPolicy S A) (z : S × A) : StochPolicy S A :=
      ⟨fun h x c => π.act (z :: h) x c, fun _ _ _ => π.nonneg .., fun _ _ => π.sum_one ..⟩
    have headFactor (π : StochPolicy S A) (x : S) (c : A) {t : ℕ}
        (v : Fin (t+1) → S × A) :
        prefixProb M π x (Fin.cons (x,c) v) =
          π.act [] x c * M.P x c (v 0).1 * prefixProb M (shift π (x,c)) (v 0).1 v := by
      let u : Fin (t+2) → S × A := Fin.cons (x,c) v
      have hist (i : Fin (t+1)) : histBefore u i.succ = (x,c) :: histBefore v i := by
        unfold histBefore
        rw [List.ofFn_succ]
        congr 1
      unfold prefixProb
      rw [if_pos (by intro h; rfl), one_mul, Fin.prod_univ_succ]
      rw [if_pos (by intro h; rfl), one_mul]
      have h0 : histBefore u 0 = [] := rfl
      change (π.act (histBefore u 0) (u 0).1 (u 0).2 * _) * _ = _
      rw [h0]
      simp only [u, Fin.cons_zero, Fin.val_zero, Nat.zero_add, Nat.lt_add_one_iff,
        show 1 ≤ t+1 by omega, dite_true, Nat.zero_lt_succ, forall_const, ite_true, one_mul]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      change π.act (histBefore u i.succ) _ _ * _ = _
      rw [hist]
      congr 1
      split <;> rename_i h
      · rw [dif_pos (by simp only [Fin.val_succ] at h ⊢; omega)]
        rfl
      · rw [dif_neg (by simp only [Fin.val_succ] at h ⊢; omega)]
    have parseAt (τ : ℕ → S × A) (t : ℕ) (e : Bool) (l : List Bool) :
        seqSat τ (visitSeq s a s' (e :: l)) t ↔
          ∃ u, t ≤ u ∧ (∀ j, t ≤ j → j < u → τ j ≠ (s,a)) ∧
            τ u = (s,a) ∧
            (τ (u+1)).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
            seqSat τ (visitSeq s a s' l) (u+1) := by
      simp [visitSeq, seqSat, evVisit, nextIn, opNext, opEventually, opNow]
    have reindex (τ : ℕ → S × A) (w : List Bool) (t : ℕ) :
        seqSat (fun j => τ (j+1)) (visitSeq s a s' w) t ↔
        seqSat τ (visitSeq s a s' w) (t+1) := by
      induction w generalizing t with
      | nil => simp [visitSeq,seqSat]
      | cons e l ih =>
        rw [parseAt, parseAt]
        constructor
        · rintro ⟨u,ht,ha,hu,hb,hl⟩
          refine ⟨u+1,by omega,?_,hu,hb,(ih _).mp hl⟩
          rintro (_ | j) hj hju
          · omega
          · exact ha j (by omega) (by omega)
        · rintro ⟨(_ | u),ht,ha,hu,hb,hl⟩
          · omega
          · exact ⟨u,by omega,fun j hj hju => ha (j+1) (by omega) (by omega),hu,hb,(ih _).mpr hl⟩
    have firstStep (τ : ℕ → S × A) (e : Bool) (l : List Bool) :
        seqSat τ (visitSeq s a s' (e :: l)) 0 ↔
        if τ 0 = (s,a) then
          (τ 1).1 ∈ (if e then ({s'} : Set S) else {s'}ᶜ) ∧
          seqSat (fun j => τ (j+1)) (visitSeq s a s' l) 0
        else seqSat (fun j => τ (j+1)) (visitSeq s a s' (e :: l)) 0 := by
      rw [reindex, reindex, parseAt]
      by_cases h : τ 0 = (s,a) <;> simp only [h, if_true, if_false] 
      · constructor
        · rintro ⟨u,_,ha,_,hb,hl⟩
          have hu : u = 0 := by by_contra! hn; exact ha 0 (by omega) (by omega) h
          subst u
          exact ⟨hb,hl⟩
        · rintro ⟨hb,hl⟩
          exact ⟨0,by omega,by omega,h,hb,hl⟩
      · rw [parseAt]
        constructor
        · rintro ⟨u,_,ha,hu,hb,hl⟩
          refine ⟨u,?_,fun j _ hj => ha j (by omega) hj,hu,hb,hl⟩
          by_contra! hh
          exact h ((show u = 0 by omega) ▸ hu)
        · rintro ⟨u,_,ha,hu,hb,hl⟩
          refine ⟨u,by omega,?_,hu,hb,hl⟩
          rintro (_ | j) _ hj
          · exact h
          · exact ha _ (by omega) hj
    let Test (B : (ℕ → S × A) → Prop) {t : ℕ} (v : Fin t → S × A) :=
      ∀ τ : ℕ → S × A, (∀ i : Fin t, τ i = v i) → B τ
    let prob (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :=
      ∑ v : Fin t → S × A, if Test B v then prefixProb M π x v else 0
    let prepend (z : S × A) (τ : ℕ → S × A) : ℕ → S × A := fun i => match i with | 0 => z | j+1 => τ j
    have preTest (B : (ℕ → S × A) → Prop) (z : S × A) {t : ℕ} (v : Fin t → S × A) :
        Test B (Fin.cons z v) ↔ Test (fun τ => B (prepend z τ)) v := by
      constructor
      · intro h τ ht
        apply h (prepend z τ)
        exact Fin.cases (by rfl) (fun i => (ht i).trans (Fin.cons_succ (α := fun _ : Fin (t+1) => S × A) z v i).symm)
      · intro h τ ht
        have he : prepend z (fun i => τ (i+1)) = τ := by
          funext i
          cases i with
          | zero => exact (ht 0).symm
          | succ i => rfl
        rw [← he]
        exact h (fun j => τ (j+1)) (fun i => (ht i.succ).trans (Fin.cons_succ ..))
    have wrong (π : StochPolicy S A) (x : S) {t : ℕ} (v : Fin (t+1) → S × A) (h : (v 0).1 ≠ x) :
        prefixProb M π x v = 0 := by
      unfold prefixProb
      rw [if_neg (fun hh => h (hh (by omega))), zero_mul]
    have probStep (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
        prob π B x (t+2) = ∑ c, π.act [] x c * ∑ y, M.P x c y *
          prob (shift π (x,c)) (fun τ => B (prepend (x,c) τ)) y (t+1) := by
      unfold prob
      rw [← (Fin.consEquiv (fun _ : Fin (t+2) => S × A)).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      change (∑ z : S, ∑ c : A, ∑ v : Fin (t+1) → S × A,
        if Test B (Fin.cons (z,c) v) then prefixProb M π x (Fin.cons (z,c) v) else 0) = _
      rw [Finset.sum_eq_single x]
      · apply Finset.sum_congr rfl
        intro c _
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_eq_single (v 0).1, preTest, headFactor]
        · split <;> simp [mul_assoc]
        · intro y _ hy
          simp [wrong _ y v (Ne.symm hy)]
        · simp
      · intro z _ hz
        apply Finset.sum_eq_zero
        intro c _
        apply Finset.sum_eq_zero
        intro v _
        simp [wrong _ x (Fin.cons (z,c) v) (by simpa using hz)]
      · simp
    let Pinf (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) := ⨆ t, prob π B x t
    let flag (B : (ℕ → S × A) → Prop) {t : ℕ} (v : Fin t → S × A) : ℝ := if Test B v then 1 else 0
    have probE (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
        prob π B x t = E π x (@flag B t) := by simp [prob,E,flag,ite_mul]
    have totalE (π : StochPolicy S A) (x : S) (t : ℕ) : E π x (fun _ : Fin t → S × A => (1 : ℝ)) = 1 := by
      have heq := liftE π x (Nat.zero_le t) (fun _ => (1 : ℝ))
      exact heq.trans (by simp [E,prefixProb])
    have probBound (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) (t : ℕ) :
        prob π B x t ≤ 1 := by
      rw [probE, ← totalE π x t]
      apply compareE π x (le_refl t)
      intro v
      unfold flag
      split <;> norm_num
    have probMono (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) : Monotone (prob π B x) := by
      intro t m hm
      rw [probE,probE]
      apply compareE π x hm
      intro v
      have ext : Test B (cut hm v) → Test B v :=
        fun h τ ht => h τ (fun i => ht (Fin.castLE hm i))
      unfold flag
      split_ifs <;> norm_num <;> tauto
    have probConv (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) :
        Filter.Tendsto (prob π B x) Filter.atTop (nhds (Pinf π B x)) :=
      tendsto_atTop_ciSup (probMono π B x) ⟨1,Set.forall_mem_range.mpr (probBound π B x)⟩
    have Pstep (π : StochPolicy S A) (B : (ℕ → S × A) → Prop) (x : S) :
        Pinf π B x = ∑ c, π.act [] x c * ∑ y, M.P x c y *
          Pinf (shift π (x,c)) (fun τ => B (prepend (x,c) τ)) y := by
      have h := (probConv π B x).comp (Filter.tendsto_add_atTop_nat 2)
      change Filter.Tendsto (fun t => prob π B x (t+2)) _ _ at h
      simp_rw [probStep] at h
      apply tendsto_nhds_unique h
      apply tendsto_finsetSum
      intro c _
      apply Filter.Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact ((probConv _ _ _).comp (Filter.tendsto_add_atTop_nat 1)).const_mul _
    have bridge (π : StochPolicy S A) (g : CompGoal S A) (x : S) :
        goalProb M π g x = Pinf π (compSat g) x := by
      unfold goalProb Pinf
      congr 1
      funext t
      unfold probUpTo prob
      apply Finset.sum_congr rfl
      intro v _
      have hh : Decides g (List.ofFn v) ↔ Test (compSat g) v := by
        constructor
        · intro h τ ht
          apply h τ
          intro i hi
          simpa using ht ⟨i,by simpa using hi⟩
        · intro h τ ht
          exact h τ (fun i => by simpa using ht i (by simpa using i.isLt))
      simp only [hh]
    let Sat (w : List Bool) (τ : ℕ → S × A) := seqSat τ (visitSeq s a s' w) 0
    let ok (e : Bool) (y : S) := y ∈ (if e then ({s'} : Set S) else {s'}ᶜ)
    let q (e : Bool) := if e then M.P s a s' else 1 - M.P s a s'
    let weight (w : List Bool) := (w.map q).prod
    have rowBit (e : Bool) : (∑ y : S, if ok e y then M.P s a y else 0) = q e := by
      cases e
      · have hh : (∑ y : S, if ok false y then M.P s a y else 0) +
              (∑ y : S, if y = s' then M.P s a y else 0) = 1 := by
            rw [← Finset.sum_add_distrib, ← M.sum_one s a]
            apply Finset.sum_congr rfl
            intro y _
            by_cases h : y = s' <;> simp [ok,h]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hh
        change _ = 1 - M.P s a s'
        linarith
      · simp [ok,q]
    have qpos (e : Bool) : 0 ≤ q e := by
      rw [← rowBit]
      exact Finset.sum_nonneg fun i _ => by split <;> first | exact M.nonneg .. | exact le_rfl
    have wpos (w : List Bool) : 0 ≤ weight w := by
      apply List.prod_nonneg
      intro z hz
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
      exact qpos e
    have full (w : List Bool) (all : ∀ e ∈ w, ∀ y, ok e y) : weight w = 1 := by
      induction w with
      | nil => rfl
      | cons e w ih =>
        have hh : q e = 1 := by simpa [← rowBit, all e (by simp)] using M.sum_one s a
        simpa [weight,hh] using ih (fun c hc => all c (by simp [hc]))
    have oneBound (π : StochPolicy S A) (x : S) (w : List Bool) :
        prob π (Sat w) x 1 ≤ weight w := by
      by_cases hw : weight w = 1
      · rw [hw]
        exact probBound .. 
      · have no (v : Fin 1 → S × A) : ¬ Test (Sat w) v := by
          intro hv
          apply hw
          apply full
          intro e he y
          let τ := prepend (v 0) (fun _ => (y,a))
          have sat : Sat w τ := hv τ (fun i => by fin_cases i; rfl)
          have aux (l : List Bool) (t : ℕ) (h : seqSat τ (visitSeq s a s' l) t) :
              ∀ c ∈ l, ok c y := by
            induction l generalizing t with
            | nil => simp
            | cons c l ih =>
              obtain ⟨u,_,_,_,hb,hl⟩ := (parseAt ..).mp h
              exact List.forall_mem_cons.mpr ⟨hb,ih _ hl⟩
          exact aux w 0 sat e he
        simpa [prob,no] using wpos w
    have probAt (π : StochPolicy S A) (B C : (ℕ → S × A) → Prop) (x : S)
        (h : ∀ τ : ℕ → S × A, (τ 0).1 = x → (B τ ↔ C τ)) (t : ℕ) :
        prob π B x (t+1) = prob π C x (t+1) := by
      unfold prob
      apply Finset.sum_congr rfl
      intro v _
      by_cases hx : (v 0).1 = x
      · have htest : Test B v ↔ Test C v := by
          constructor <;> intro hv τ ht
          · exact (h τ ((congrArg Prod.fst (ht 0)).trans hx)).mp (hv τ ht)
          · exact (h τ ((congrArg Prod.fst (ht 0)).trans hx)).mpr (hv τ ht)
        simp only [htest]
      · simp [wrong π x v hx]
    have nilProb (π : StochPolicy S A) (x : S) (t : ℕ) : prob π (Sat []) x t = 1 := by
      rw [probE, ← totalE π x t]
      congr 1
      funext v
      exact if_pos (fun _ _ => trivial)
    have noProb (π : StochPolicy S A) (x : S) (t : ℕ) :
        prob π (fun _ => False) x t = 0 := by
      have no (v : Fin t → S × A) : ¬ Test (fun _ => False) v := by
        intro h
        exact h (fun i => if hi : i < t then v ⟨i,hi⟩ else (x,a)) (by intro i; simp [i.isLt])
      simp [prob,no]
    have oneAction (π : StochPolicy S A) (z : S × A) (y : S) (e : Bool) (l : List Bool) (t : ℕ) :
        prob π (fun τ => Sat (e::l) (prepend z τ)) y (t+1) =
        if z = (s,a) then (if ok e y then prob π (Sat l) y (t+1) else 0)
        else prob π (Sat (e::l)) y (t+1) := by
      have deriv (τ : ℕ → S × A) : Sat (e::l) (prepend z τ) ↔
          if z = (s,a) then ok e (τ 0).1 ∧ Sat l τ else Sat (e::l) τ := firstStep .. 
      by_cases hz : z = (s,a)
      · rw [if_pos hz]
        by_cases he : ok e y
        · rw [if_pos he]
          exact probAt _ _ _ _ (fun τ ht => by simp only [deriv,if_pos hz,ht,he,true_and]) _
        · rw [if_neg he, ← noProb π y (t+1)]
          exact probAt _ _ _ _ (fun τ ht => by simp only [deriv,if_pos hz,ht,he,false_and]) _
      · rw [if_neg hz]
        exact probAt _ _ _ _ (fun τ _ => by rw [deriv,if_neg hz]) _
    have sumBit (e : Bool) (k : ℝ) :
        (∑ y, M.P s a y * (if ok e y then k else 0)) = q e * k := by
      rw [← rowBit, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : ok e y <;> simp [h]
    have upper (t : ℕ) (π : StochPolicy S A) (x : S) (w : List Bool) :
        prob π (Sat w) x (t+1) ≤ weight w := by
      induction t generalizing π x w with
      | zero => exact oneBound ..
      | succ t ih =>
        cases w with
        | nil => rw [nilProb]; exact le_rfl
        | cons e l =>
          rw [probStep]
          calc
            _ ≤ ∑ c, π.act [] x c * weight (e::l) := by
              apply Finset.sum_le_sum
              intro c _
              apply mul_le_mul_of_nonneg_left _ (π.nonneg ..)
              simp_rw [oneAction]
              by_cases h : (x,c) = (s,a)
              · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
                simp only [if_true]
                rw [show weight (e::l) = q e * weight l from rfl, ← sumBit]
                apply Finset.sum_le_sum
                intro y _
                apply mul_le_mul_of_nonneg_left _ (M.nonneg ..)
                split <;> first | exact ih .. | exact le_rfl
              · simp only [if_neg h]
                calc
                  _ ≤ ∑ y, M.P x c y * weight (e::l) := Finset.sum_le_sum fun y _ =>
                    mul_le_mul_of_nonneg_left (ih ..) (M.nonneg ..)
                  _ = _ := by rw [← Finset.sum_mul,M.sum_one,one_mul]
            _ = _ := by rw [← Finset.sum_mul,π.sum_one,one_mul]
    have upInf (π : StochPolicy S A) (x : S) (w : List Bool) : Pinf π (Sat w) x ≤ weight w :=
      le_of_tendsto ((probConv π (Sat w) x).comp (Filter.tendsto_add_atTop_nat 1))
        (Filter.Eventually.of_forall fun t => upper t π x w)
    have jump (π : StochPolicy S A) (z : S × A) (y : S) (e : Bool) (l : List Bool) :
        Pinf π (fun τ => Sat (e::l) (prepend z τ)) y =
        if z = (s,a) then (if ok e y then Pinf π (Sat l) y else 0)
        else Pinf π (Sat (e::l)) y := by
      have h := (probConv π (fun τ => Sat (e::l) (prepend z τ)) y).comp (Filter.tendsto_add_atTop_nat 1)
      change Filter.Tendsto (fun t => prob π _ y (t+1)) _ _ at h
      simp_rw [oneAction] at h
      split_ifs at h ⊢ <;> apply tendsto_nhds_unique h <;>
        first | exact (probConv _ _ _).comp (Filter.tendsto_add_atTop_nat 1) | exact tendsto_const_nhds
    let U : StochPolicy S A := ⟨fun _ _ _ => 1 / Fintype.card A, by intros; positivity,
      by intros; simp [Fintype.card_ne_zero]⟩
    have nilInf (π : StochPolicy S A) (x : S) : Pinf π (Sat []) x = 1 := by
      simp [Pinf,nilProb]
    have uniformVal (w : List Bool) (x : S) : Pinf U (Sat w) x = weight w := by
      induction w generalizing x with
      | nil => exact nilInf .. 
      | cons e l ih =>
        let V (x : S) := Pinf U (Sat (e::l)) x
        let k := weight (e::l)
        have bell (x : S) : V x = (∑ c : A, ∑ y, M.P x c y *
            (if (x,c) = (s,a) then (if ok e y then weight l else 0) else V y)) / Fintype.card A := by
          rw [show V x = _ from Pstep U (Sat (e::l)) x]
          change (∑ c, (1 / (Fintype.card A : ℝ)) * ∑ y, M.P x c y *
              Pinf U (fun τ => Sat (e::l) (prepend (x,c) τ)) y) = _
          simp_rw [jump,ih]
          rw [← Finset.mul_sum]
          ring
        have hd := Kfixed (fun y => k - V y) (fun y => sub_nonneg.mpr (upInf U y _)) (by
          intro z
          rw [bell z]
          unfold K
          rw [eq_sub_iff_add_eq, ← add_div, ← Finset.sum_add_distrib]
          have row (c : A) : (∑ y, M.P z c y * (if (z,c) = (s,a) then 0 else k - V y)) +
              (∑ y, M.P z c y * (if (z,c) = (s,a) then (if ok e y then weight l else 0) else V y)) = k := by
            by_cases h : (z,c) = (s,a)
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
              simp only [if_true,mul_zero,Finset.sum_const_zero,zero_add]
              exact sumBit .. 
            · simp only [if_neg h]
              rw [← Finset.sum_add_distrib]
              simp_rw [← mul_add, sub_add_cancel]
              rw [← Finset.sum_mul,M.sum_one,one_mul]
          simp_rw [row]
          simp [Fintype.card_ne_zero])
        exact (sub_eq_zero.mp (hd x)).symm
    have weightW (w : Fin n → Bool) : weight (List.ofFn w) = val (onesCount w) := by
      have card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => w i = true)
      simp only [Finset.card_univ,Fintype.card_fin] at card
      unfold weight q val onesCount
      rw [List.map_ofFn,List.prod_ofFn]
      simp only [Function.comp_apply,Finset.prod_ite,Finset.prod_const]
      congr 2
      omega
    have start (w : Fin n → Bool) (τ : ℕ → S × A) :
        compSat [word w] τ ↔ (τ 0).2 = b ∧ Sat (List.ofFn w) τ := by
      simp only [compSat,List.mem_singleton,exists_eq_left]
      exact Iff.rfl
    have shifted (z : S × A) : shift πstar z = U := by
      unfold shift πstar U
      congr 1
    constructor
    · intro w
      rw [bridge,Pstep]
      change (∑ c, (if c = b then (1:ℝ) else 0) * _) = _
      rw [Finset.sum_eq_single b]
      · simp only [if_true,one_mul,shifted,← weightW]
        have eqB : (fun τ => compSat [word w] (prepend (s₀,b) τ)) =
            (fun τ => Sat (List.ofFn w) (prepend (s₀,b) τ)) := by
          funext τ
          exact propext ((start ..).trans (and_iff_right rfl))
        rw [eqB]
        generalize List.ofFn w = l
        cases l with
        | nil =>
          have hh : (fun τ => Sat [] (prepend (s₀,b) τ)) = Sat [] := rfl
          simp_rw [hh,nilInf,mul_one]
          exact M.sum_one ..
        | cons e l =>
          simp_rw [jump,uniformVal]
          by_cases h : (s₀,b) = (s,a)
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
            simp only [if_true]
            exact sumBit ..
          · simp only [if_neg h, ← Finset.sum_mul, M.sum_one,one_mul]
      · intro c _ hc
        simp [hc]
      · simp
    · intro π w
      rw [bridge, ← weightW]
      apply le_trans _ (upInf π s₀ (List.ofFn w))
      apply ciSup_le
      intro t
      apply le_trans _ (le_ciSup (show BddAbove _ from ⟨1,Set.forall_mem_range.mpr (probBound π (Sat (List.ofFn w)) s₀)⟩) t)
      rw [probE,probE]
      apply compareE π s₀ (le_refl t)
      intro v
      have himp : Test (compSat [word w]) (cut (le_refl t) v) → Test (Sat (List.ofFn w)) v :=
        fun h τ ht => ((start w τ).mp (h τ ht)).2
      unfold flag
      split_ifs <;> norm_num <;> tauto

  let query (n : ℕ) (e : Bool) (k l : ℕ) :=
    [pad (branch a e k) (6*n+1-(branch a e k).length),
     pad (branch b (!e) l) (6*n+1-(branch b (!e) l).length)]
  have comp (n : ℕ) (e : Bool) (k l : ℕ) (hk : k ≤ 3*n) (hl : l ≤ 3*n)
      (M : CMP S A) (hM : M.IsCommunicating) (π : GCStochPolicy S S A)
      (det : ∀ ψ, (π ψ).IsDeterministic)
      (opt : IsDeltaOptimal M δ (PsiDepthWidth (6*n+1) 2) π) :
      let μ := π (query n e k l)
      let u := value (M.P s a s') e k
      let v := value (M.P s a s') (!e) l
      (μ.act [] s a = 1 → (1-δ)*v ≤ u) ∧ (μ.act [] s a ≠ 1 → (1-δ)*u ≤ v) := by
    let g := [branch a e k]
    let h := [branch b (!e) l]
    let Q := query n e k l
    let μ := π Q
    change (μ.act [] s a = 1 → _) ∧ (μ.act [] s a ≠ 1 → _)
    have req (c : A) (f : Bool) (i : ℕ) (τ : ℕ → S × A)
        (hh : compSat [branch c f i] τ) : (τ 0).2 = c := by
      obtain ⟨z,hz,hs⟩ := hh
      obtain rfl := List.mem_singleton.mp hz
      exact hs.1
    obtain ⟨add,ρ,hρ⟩ := evaluate M hM s a k
    obtain ⟨_,σ,hσ⟩ := evaluate M hM s b l
    have dis : IsIncompatible g h := fun τ hg hh =>
      hb ((req _ _ _ τ hh).symm.trans (req _ _ _ τ hg))
    have eqg (ν : StochPolicy S A) : goalProb M ν Q s = goalProb M ν (g++h) s := by
      have eqs (τ : ℕ → S × A) : compSat Q τ ↔ compSat (g++h) τ := by
        simp [Q,query,g,h,compSat,or_and_right,exists_or,append_sat]
      have dec (z : List (S × A)) : Decides Q z ↔ Decides (g++h) z := by
        unfold Decides
        simp_rw [eqs]
      simp only [goalProb, probUpTo, dec]
    have plus (ν : StochPolicy S A) := (eqg ν).trans (add g h dis ν)
    have pos (ρ : StochPolicy S A) (f : CompGoal S A) : 0 ≤ goalProb M ρ f s := by
      apply Real.iSup_nonneg
      intro t
      apply Finset.sum_nonneg
      intro u _
      split
      · unfold prefixProb
        apply mul_nonneg
        · split <;> norm_num
        · apply Finset.prod_nonneg
          intro i _
          apply mul_nonneg (ρ.nonneg ..)
          split
          · apply M.nonneg
          · norm_num
      · exact le_rfl

    have bd : BddAbove (Set.range fun ν : StochPolicy S A => goalProb M ν Q s) :=
      ⟨_,Set.forall_mem_range.mpr fun ν => (plus ν).le.trans
        (add_le_add ((hρ e).2 ν) ((hσ (!e)).2 ν))⟩
    have len (c : A) (f : Bool) (i : ℕ) : (branch c f i).length = 2*i+1 := by
      have vlen (w : List Bool) : (visitSeq s a s' w).length = 2*w.length := by
        induction w with
        | nil => rfl
        | cons e l ih =>
          change (visitSeq s a s' l).length + 2 = 2*(l.length+1)
          omega
      change (visitSeq s a s' _).length + 1 = _
      rw [vlen,List.length_ofFn]
    have mem : Q ∈ PsiDepthWidth (6*n+1) 2 := member _ _ _ (by rw [len]; omega) (by rw [len]; omega)
    have scale : 0 ≤ 1-δ := by linarith
    have best (ν : StochPolicy S A) : (1-δ)*goalProb M ν Q s ≤ goalProb M μ Q s :=
      (mul_le_mul_of_nonneg_left (le_ciSup bd ν) scale).trans (opt Q mem s)
    have lo := (mul_le_mul_of_nonneg_left ((hρ e).1.ge.trans ((le_add_of_nonneg_right (pos ρ h)).trans (plus ρ).ge)) scale).trans (best ρ)
    have hi := (mul_le_mul_of_nonneg_left ((hσ (!e)).1.ge.trans ((le_add_of_nonneg_left (pos σ g)).trans (plus σ).ge)) scale).trans (best σ)
    have zero (c d : A) (ne : c ≠ d) (one : μ.act [] s d = 1) : μ.act [] s c = 0 := by
      have hh := Finset.sum_le_sum_of_subset_of_nonneg (s := {c,d}) (t := Finset.univ)
        (f := μ.act [] s) (Finset.subset_univ _) (fun i _ _ => μ.nonneg ..)
      simp [ne,one,μ.sum_one] at hh
      exact le_antisymm hh (μ.nonneg ..)
    constructor
    · intro one
      rw [plus, factor M μ b a hb.symm h (req b (!e) l), zero b a hb one, zero_mul, add_zero] at hi
      exact hi.trans ((hρ e).2 μ)
    · intro no
      obtain ⟨d,hd⟩ := det Q [] s
      have ne : a ≠ d := fun he => no (he.symm ▸ hd)
      rw [plus, factor M μ a b hb g (req a e k), zero a d ne hd, zero_mul, zero_add] at lo
      exact lo.trans ((hσ (!e)).2 μ)
  refine ⟨4, 4, ?_⟩
  intro n hn
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have npos : 0 < (n:ℝ) := by linarith
  have log1 : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le npos).2 (Real.exp_one_lt_three.le.trans (by linarith))
  let err := 4 * Real.log n / n
  have mesh (p q : ℝ) (hp : 0 ≤ p) (hp' : p < 1/2) (hq : q ≤ 1)
      (gap : err < q-p) :
      ∃ k ≤ 3*n, p^k < (1-δ)*(1-p)^n ∧ (1-q)^n < (1-δ)*q^k := by
    have big := (div_lt_iff₀ npos).mp gap
    change 4 * Real.log n < (q-p)*n at big
    have pq : p < q := by
      by_contra! h
      linarith only [big,log1,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) npos.le]
    have hqn : (n:ℝ)⁻¹ < q/4 := by
      rw [inv_eq_one_div, div_lt_iff₀ npos]
      nlinarith only [big, log1, mul_nonneg hp npos.le]
    have ee : Real.exp ((n:ℝ)*(-(q-p))) < (n:ℝ)⁻¹ := by
      calc
        _ < Real.exp (-Real.log n) := Real.exp_lt_exp.mpr (by linarith only [big,log1])
        _ = _ := by rw [Real.exp_neg, Real.exp_log npos]
    have ee' : (1-q)^n < (1-p)^n*(q/4) := calc
      _ ≤ ((1-p)*Real.exp (-(q-p)))^n := by
        apply pow_le_pow_left₀ (by linarith) 
        have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(q-p))) (show 0 ≤ 1-p by linarith)
        nlinarith only [hh,mul_nonneg hp (sub_nonneg.mpr pq.le)]
      _ = (1-p)^n * Real.exp ((n:ℝ)*(-(q-p))) := by rw [mul_pow,Real.exp_nat_mul]
      _ < _ := mul_lt_mul_of_pos_left (ee.trans hqn) (pow_pos (by linarith) _)
    have base : 0 < (1-p)^n := pow_pos (by linarith) _
    have reach : p^(n+1) < (1/2:ℝ)*(1-p)^n := by
      rw [pow_succ]
      calc
        _ ≤ (1-p)^n * p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp (by linarith) _) hp
        _ < _ := by rw [mul_comm (1/2:ℝ)]; exact mul_lt_mul_of_pos_left hp' base
    have ex : ∃ k, p^k < (1/2:ℝ)*(1-p)^n := ⟨_,reach⟩
    let k := Nat.find ex
    have hit : p^k < (1/2:ℝ)*(1-p)^n := Nat.find_spec ex
    have kn : k ≤ n+1 := Nat.find_min' ex reach
    refine ⟨k, by omega, hit.trans_le (mul_le_mul_of_nonneg_right (by linarith) base.le), ?_⟩
    have hk : k ≠ 0 := by
      intro h
      rw [h,pow_zero] at hit
      linarith [pow_le_one₀ (n := n) (show 0 ≤ 1-p by linarith) (show 1-p ≤ 1 by linarith)]
    have prev : (1/2:ℝ)*(1-p)^n ≤ p^(k-1) := le_of_not_gt (Nat.find_min ex (show k-1 < k by omega))
    have v := mul_le_mul_of_nonneg_right (prev.trans (pow_le_pow_left₀ hp pq.le _)) (hp.trans pq.le)
    rw [← pow_succ,show k-1+1=k by omega] at v
    nlinarith only [ee',v,mul_nonneg (show 0 ≤ 1/2-δ by linarith) (pow_nonneg (hp.trans pq.le) k)]
  let Fits (π : GCStochPolicy S S A) (M : CMP S A) :=
    M.IsCommunicating ∧ IsDeltaOptimal M δ (PsiDepthWidth (6*n+1) 2) π
  let est (π : GCStochPolicy S S A) : ℝ :=
    if h : ∃ M, Fits π M then (Classical.choose h).P s a s' else 0
  refine ⟨est, ?_⟩
  intro M hM π det opt
  have fits : Fits π M := ⟨hM,opt⟩
  have existsM : ∃ M, Fits π M := ⟨M,fits⟩
  let D := Classical.choose existsM
  have hD : Fits π D := Classical.choose_spec existsM
  have bounds (X : CMP S A) : X.P s a s' ≤ 1 := (Finset.single_le_sum
    (fun i _ => X.nonneg s a i) (Finset.mem_univ s')).trans_eq (X.sum_one ..)
  have ordered (X Y : CMP S A) (hx : Fits π X) (hy : Fits π Y) :
      Y.P s a s' - X.P s a s' ≤ err := by
    by_contra! bad
    let p := X.P s a s'
    let q := Y.P s a s'
    change err < q-p at bad
    have sep (U V : CMP S A) (hu : Fits π U) (hv : Fits π V) (e : Bool) (k : ℕ) (hk : k ≤ 3*n)
        (left : value (U.P s a s') e k < (1-δ)*value (U.P s a s') (!e) n)
        (right : value (V.P s a s') (!e) n < (1-δ)*value (V.P s a s') e k) : False := by
      have u := comp n e k n hk (by omega) U hu.1 π det hu.2
      have v := comp n e k n hk (by omega) V hv.1 π det hv.2
      by_cases ha : (π (query n e k n)).act [] s a = 1
      · exact left.not_ge (u.1 ha)
      · exact right.not_ge (v.2 ha)
    by_cases half : p < 1/2
    · obtain ⟨k,hk,l,r⟩ := mesh p q (X.nonneg ..) half (bounds Y) bad
      exact sep X Y hx hy true k hk l r
    · have ep : 0 < err := div_pos (by linarith) npos
      obtain ⟨k,hk,l,r⟩ := mesh (1-q) (1-p) (sub_nonneg.mpr (bounds Y)) (by linarith)
        (by linarith only [show 0 ≤ p from X.nonneg ..]) (by linarith)
      apply sep Y X hy hx false k hk
      · simpa [value,q,sub_sub_cancel] using l
      · simpa [value,p,sub_sub_cancel] using r
  change |est π - M.P s a s'| ≤ _
  rw [show est π = D.P s a s' by simp [est,D,existsM],abs_le]
  exact ⟨by linarith only [ordered D M hD fits], ordered M D fits hD⟩

end GeneralAgentsPO
