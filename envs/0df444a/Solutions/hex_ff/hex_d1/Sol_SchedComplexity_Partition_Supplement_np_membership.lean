-- Prove2me | solution 1 for SchedComplexity.Partition.Supplement.np_membership
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:52:07.031554+00:00
-- url     : https://prove2.me/submissions/fd77c328-8c9d-4011-b5bb-779088954547

import Mathlib
import Definitions.hex_e9.hex_62.Def_SchedComplexity_Partition_Supplement_Family

open SchedComplexity
open SchedComplexity.Partition
open SchedComplexity.Partition.Supplement

open CookPvsNP ProjSchedTW.Complexity
set_option maxHeartbeats 0

theorem solution (P : Problem) (hP : P.Valid) :
    P.language ∈ NP BSym := by
      let passRes {S Γ : Type} (f : S → Γ → S × Γ) (s : S) (u : List Γ) : S × List Γ :=
        u.foldl (fun p c => ((f p.1 c).1, p.2 ++ [(f p.1 c).2])) (s, [])
      let swStep {S Γ : Type} (f : S → Γ → S × Γ) (g : S → S ⊕ Bool) :
          (S × List Γ) ⊕ Bool → (S × List Γ) ⊕ Bool := fun p => match p with
            | Sum.inr b => Sum.inr b
            | Sum.inl (s, u) => match g (passRes f s u).1 with
                | Sum.inl s' => Sum.inl (s', (passRes f s u).2)
                | Sum.inr b => Sum.inr b
      let SD {Sym : Type} (L : Lang Sym) : Prop :=
        ∃ (Γ S : Type) (_ : Fintype Γ) (_ : Fintype S) (ι : Sym → Γ) (f : S → Γ → S × Γ)
          (g : S → S ⊕ Bool) (s0 : S) (k : ℕ), ∀ u : List Sym, ∃ n, n ≤ u.length ^ k + k ∧ ∃ b : Bool,
            (swStep f g)^[n] (Sum.inl (s0, u.map ι)) = Sum.inr b ∧ (b = true ↔ u ∈ L)
      let Lin2 {F : ℕ} (R : (Fin F → ℕ) → (Fin F → ℕ) → Prop) : Prop :=
        ∃ (q : ℕ) (c : Fin q → Fin 2 → Fin F → ℤ) (b : Fin q → ℤ) (Φ : (Fin q → Prop) → Prop),
          ∀ x y, R x y ↔ Φ (fun l => (∑ i, c l 0 i * (x i : ℤ)) + (∑ i, c l 1 i * (y i : ℤ)) ≤ b l)
      let LinF {F : ℕ} (φ : (Fin F → ℕ) → (Fin F → ℕ) → ℤ) : Prop :=
        ∃ (c : Fin 2 → Fin F → ℤ) (b : ℤ),
          ∀ x y, φ x y = (∑ i, c 0 i * (x i : ℤ)) + (∑ i, c 1 i * (y i : ℤ)) + b
      let MasterLang {F : ℕ} (flag num : Fin F) (A Z : (Fin F → ℕ) → Prop)
          (C R : (Fin F → ℕ) → (Fin F → ℕ) → Prop) (k : ℕ) : Lang BSym :=
        { w | 2 ≤ w.length ∧ ∃ recs : List (Fin F → ℕ),
            recs.length ≤ w.length ^ k + k ∧
            (∀ r ∈ recs, ∀ i, r i < 2 ^ (w.length ^ k + k)) ∧
            (∃ a, recs.head? = some a ∧ A a) ∧ (∃ z, recs.getLast? = some z ∧ Z z) ∧
            recs.IsChain C ∧ (∀ a ∈ recs, ∀ b ∈ recs, R a b) ∧
            w = encNats ((recs.filter (fun r => r flag = 1)).map (fun r => r num)) }
      have sweepP_pass_cons {S Γ : Type} (f : S → Γ → S × Γ) (s : S) (c : Γ) (u : List Γ) :
          passRes f s (c :: u) =
            ((passRes f (f s c).1 u).1, (f s c).2 :: (passRes f (f s c).1 u).2) := by
        have key : ∀ (u : List Γ) (s : S) (acc : List Γ),
            u.foldl (fun p c => ((f p.1 c).1, p.2 ++ [(f p.1 c).2])) (s, acc) =
              ((passRes f s u).1, acc ++ (passRes f s u).2) := by
          intro u
          induction u with
          | nil => intro s acc; simp [passRes]
          | cons a u ih =>
            intro s acc
            simp only [passRes, List.foldl_cons, List.nil_append]
            rw [ih, ih]
            simp
        have h := key u (f s c).1 [(f s c).2]
        simpa [passRes] using h
      have sweepP_pass_len {S Γ : Type} (f : S → Γ → S × Γ) (u : List Γ) :
          ∀ s : S, (passRes f s u).2.length = u.length := by
        induction u with
        | nil => intro s; simp [passRes]
        | cons a u ih => intro s; rw [sweepP_pass_cons]; simp [ih]
      have sweepP_run_add {Γ : Type} (M : TM Γ) (a b : ℕ) (c : Cfg Γ M.Q) :
          M.run (a + b) c = M.run b (M.run a c) := by
        clear sweepP_pass_cons sweepP_pass_len
        simp only [TM.run]
        rw [Nat.add_comm, Function.iterate_add_apply]
      have sweepP_run_halt {Γ : Type} (M : TM Γ) (c : Cfg Γ M.Q) (h : M.IsHalting c) (n : ℕ) :
          M.run n c = c := by
        clear sweepP_pass_cons sweepP_pass_len
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [sweepP_run_add, ih]
          simp [TM.run, TM.step, h]
      have sweepP_step_right {Γ : Type} (M : TM Γ) (q q' : M.Q) (l r : List (Option Γ))
          (a a' : Option Γ) (h1 : q ≠ M.qaccept) (h2 : q ≠ M.qreject)
          (h : M.δ q a = (q', a', Move.right)) :
          M.run 1 ⟨q, l, a, r⟩ = ⟨q', a' :: l, r.headD none, r.tail⟩ := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt
        simp [TM.run, TM.step, TM.IsHalting, h1, h2, h]
      have sweepP_step_left {Γ : Type} (M : TM Γ) (q q' : M.Q) (l r : List (Option Γ))
          (a a' : Option Γ) (h1 : q ≠ M.qaccept) (h2 : q ≠ M.qreject)
          (h : M.δ q a = (q', a', Move.left)) :
          M.run 1 ⟨q, l, a, r⟩ = ⟨q', l.tail, l.headD none, a' :: r⟩ := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right
        cases l <;> simp [TM.run, TM.step, TM.IsHalting, h1, h2, h]
      have sweepP_machine {Sym Γ S : Type} [Fintype S] (ι : Sym → Γ) (f : S → Γ → S × Γ)
          (g : S → S ⊕ Bool) (s0 : S) :
          ∃ (M : TM (Sym ⊕ Γ)) (R B : S → M.Q), M.q₀ = R s0 ∧
            (∀ s, R s ≠ M.qaccept ∧ R s ≠ M.qreject ∧ B s ≠ M.qaccept ∧ B s ≠ M.qreject) ∧
            (∀ s x, M.δ (R s) (some x) = (R (f s (Sum.elim ι id x)).1,
              some (Sum.inr (f s (Sum.elim ι id x)).2), Move.right)) ∧
            (∀ s s', g s = Sum.inl s' → M.δ (R s) none = (B s', none, Move.left)) ∧
            (∀ s b, g s = Sum.inr b →
              M.δ (R s) none = (if b = true then M.qaccept else M.qreject, none, Move.left)) ∧
            (∀ s x, M.δ (B s) (some x) = (B s, some x, Move.left)) ∧
            (∀ s, M.δ (B s) none = (R s, none, Move.right)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left
        classical
        refine ⟨{ Q := (S ⊕ S) ⊕ Bool
                  q₀ := Sum.inl (Sum.inl s0)
                  qaccept := Sum.inr true
                  qreject := Sum.inr false
                  accept_ne_reject := by simp
                  δ := fun q a =>
                    Sum.elim
                      (Sum.elim
                        (fun s => a.elim
                          (Sum.elim (fun s' => (Sum.inl (Sum.inr s'), none, Move.left))
                            (fun b => (Sum.inr b, none, Move.left)) (g s))
                          (fun x => (Sum.inl (Sum.inl (f s (Sum.elim ι id x)).1),
                            some (Sum.inr (f s (Sum.elim ι id x)).2), Move.right)))
                        (fun s => a.elim
                          (Sum.inl (Sum.inl s), none, Move.right)
                          (fun x => (Sum.inl (Sum.inr s), some x, Move.left))))
                      (fun b => (Sum.inr b, a, Move.left)) q },
          fun s => Sum.inl (Sum.inl s), fun s => Sum.inl (Sum.inr s), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro s; simp
        · intro s x; rfl
        · intro s s' h; simp [h]
        · intro s b h; cases b <;> simp [h]
        · intro s x; rfl
        · intro s; rfl
      have sweepP_right {Sym Γ S : Type} (ι : Sym → Γ) (f : S → Γ → S × Γ)
          (M : TM (Sym ⊕ Γ)) (R : S → M.Q)
          (hR : ∀ s, R s ≠ M.qaccept ∧ R s ≠ M.qreject)
          (h1 : ∀ s x, M.δ (R s) (some x) = (R (f s (Sum.elim ι id x)).1,
              some (Sum.inr (f s (Sum.elim ι id x)).2), Move.right))
          (K : List (Sym ⊕ Γ)) :
          ∀ (s : S) (l : List (Option (Sym ⊕ Γ))) (m : ℕ), ∃ m' : ℕ,
            M.run K.length ⟨R s, l, (K.map some ++ List.replicate m none).headD none,
                (K.map some ++ List.replicate m none).tail⟩ =
              ⟨R (passRes f s (K.map (Sum.elim ι id))).1,
                (((passRes f s (K.map (Sum.elim ι id))).2.map Sum.inr).reverse.map some) ++ l,
                none, List.replicate m' none⟩ := by
        clear sweepP_pass_len sweepP_run_halt sweepP_step_left sweepP_machine
        induction K with
        | nil =>
          intro s l m
          cases m with
          | zero => exact ⟨0, by simp [TM.run, passRes]⟩
          | succ m => exact ⟨m, by simp [TM.run, passRes, List.replicate_succ]⟩
        | cons x K ih =>
          intro s l m
          obtain ⟨m', hm'⟩ := ih (f s (Sum.elim ι id x)).1
            (some (Sum.inr (f s (Sum.elim ι id x)).2) :: l) m
          refine ⟨m', ?_⟩
          rw [List.length_cons, Nat.add_comm, sweepP_run_add]
          simp only [List.map_cons, List.cons_append, List.headD_cons, List.tail_cons]
          rw [sweepP_step_right M _ _ _ _ _ _ (hR s).1 (hR s).2 (h1 s x), hm', sweepP_pass_cons]
          simp
      have sweepP_left {Γ S : Type}
          (M : TM Γ) (B : S → M.Q)
          (hB : ∀ s, B s ≠ M.qaccept ∧ B s ≠ M.qreject)
          (h1 : ∀ s x, M.δ (B s) (some x) = (B s, some x, Move.left))
          (s : S) (j : ℕ) (K : List Γ) :
          ∀ (r : List (Option Γ)), ∃ j' : ℕ,
            M.run K.length ⟨B s, (K.map some ++ List.replicate j none).tail,
                (K.map some ++ List.replicate j none).headD none, r⟩ =
              ⟨B s, List.replicate j' none, none, K.reverse.map some ++ r⟩ := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_halt sweepP_step_right sweepP_machine sweepP_right
        induction K with
        | nil =>
          intro r
          cases j with
          | zero => exact ⟨0, by simp [TM.run]⟩
          | succ m => exact ⟨m, by simp [TM.run, List.replicate_succ]⟩
        | cons x K ih =>
          intro r
          obtain ⟨j', hj'⟩ := ih (some x :: r)
          refine ⟨j', ?_⟩
          rw [List.length_cons, Nat.add_comm, sweepP_run_add]
          simp only [List.map_cons, List.cons_append, List.headD_cons, List.tail_cons]
          rw [sweepP_step_left M _ _ _ _ _ _ (hB s).1 (hB s).2 (h1 s x), hj']
          simp
      have sweepP_iter {Sym Γ S : Type} (ι : Sym → Γ) (f : S → Γ → S × Γ) (g : S → S ⊕ Bool)
          (M : TM (Sym ⊕ Γ)) (R B : S → M.Q)
          (hne : ∀ s, R s ≠ M.qaccept ∧ R s ≠ M.qreject ∧ B s ≠ M.qaccept ∧ B s ≠ M.qreject)
          (h1 : ∀ s x, M.δ (R s) (some x) = (R (f s (Sum.elim ι id x)).1,
              some (Sum.inr (f s (Sum.elim ι id x)).2), Move.right))
          (h2 : ∀ s s', g s = Sum.inl s' → M.δ (R s) none = (B s', none, Move.left))
          (h3 : ∀ s b, g s = Sum.inr b →
              M.δ (R s) none = (if b = true then M.qaccept else M.qreject, none, Move.left))
          (h4 : ∀ s x, M.δ (B s) (some x) = (B s, some x, Move.left))
          (h5 : ∀ s, M.δ (B s) none = (R s, none, Move.right)) (b : Bool) (N : ℕ) (n : ℕ) :
          ∀ (s : S) (K : List (Sym ⊕ Γ)) (j m : ℕ), K.length = N →
            (swStep f g)^[n] (Sum.inl (s, K.map (Sum.elim ι id))) = Sum.inr b →
            ∃ t ≤ n * (2 * N + 2),
              (M.run t ⟨R s, List.replicate j none, (K.map some ++ List.replicate m none).headD none,
                (K.map some ++ List.replicate m none).tail⟩).state =
                  if b = true then M.qaccept else M.qreject := by
        clear sweepP_pass_cons sweepP_run_halt sweepP_machine
        have hfix : ∀ (n : ℕ) (b' : Bool), (swStep f g)^[n] (Sum.inr b') = Sum.inr b' := by
          intro n b'
          induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply]; exact ih
        induction n with
        | zero => intro s K j m _ h; simp at h
        | succ n ih =>
          intro s K j m hK h
          obtain ⟨m', hm'⟩ := sweepP_right ι f M R (fun s => ⟨(hne s).1, (hne s).2.1⟩) h1 K s
            (List.replicate j none) m
          rw [Function.iterate_succ_apply] at h
          generalize hp : passRes f s (K.map (Sum.elim ι id)) = p at hm' h
          have hlen : p.2.length = N := by
            rw [← hp, sweepP_pass_len, List.length_map, hK]
          cases hg : g p.1 with
          | inr b' =>
            have hs : swStep f g (Sum.inl (s, K.map (Sum.elim ι id))) = Sum.inr b' := by
              simp [swStep, hp, hg]
            rw [hs, hfix] at h
            have hb : b' = b := by simpa using h
            subst hb
            refine ⟨N + 1, by nlinarith, ?_⟩
            rw [sweepP_run_add, ← hK, hm',
              sweepP_step_left M _ _ _ _ _ _ (hne _).1 (hne _).2.1 (h3 _ _ hg)]
          | inl s' =>
            have hs : swStep f g (Sum.inl (s, K.map (Sum.elim ι id))) = Sum.inl (s', p.2) := by
              simp [swStep, hp, hg]
            rw [hs] at h
            obtain ⟨j', hj'⟩ := sweepP_left M B (fun s => ⟨(hne s).2.2.1, (hne s).2.2.2⟩) h4 s' j
              (p.2.map Sum.inr).reverse (none :: List.replicate m' none)
            obtain ⟨t, ht, hrun⟩ := ih s' (p.2.map Sum.inr) (j' + 1) (m' + 1) (by simpa using hlen)
              (by simpa using h)
            refine ⟨N + (1 + (N + (1 + t))), by nlinarith, ?_⟩
            have hl2 : (p.2.map (Sum.inr : Γ → Sym ⊕ Γ)).reverse.length = N := by simpa using hlen
            rw [hl2] at hj'
            rw [hK] at hm'
            rw [sweepP_run_add, hm', sweepP_run_add,
              sweepP_step_left M _ _ _ _ _ _ (hne _).1 (hne _).2.1 (h2 _ _ hg),
              sweepP_run_add, hj', sweepP_run_add,
              sweepP_step_right M _ _ _ _ _ _ (hne _).2.2.1 (hne _).2.2.2 (h5 _)]
            rw [List.reverse_reverse]
            exact hrun
      have sweepP_bound (l k n t : ℕ) (hn : n ≤ l ^ k + k) (ht : t ≤ n * (2 * l + 2)) :
          t ≤ l ^ (4 * k + 4) + (4 * k + 4) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter
        have h0 : t ≤ (l ^ k + k) * (2 * l + 2) := ht.trans (Nat.mul_le_mul_right _ hn)
        rcases Nat.lt_or_ge l 2 with hl | hl
        · have h1 : l ^ k ≤ 1 := pow_le_one₀ (Nat.zero_le l) (by omega)
          interval_cases l
          · have h2 : (0 ^ k + k) * (2 * 0 + 2) ≤ (1 + k) * (2 * 0 + 2) :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_right h1 k)
            refine le_trans ?_ (Nat.le_add_left _ _)
            omega
          · simp only [one_pow] at *
            omega
        · have hk : k + 1 ≤ l ^ k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hl k)
          have h1 : 1 ≤ l ^ k := by omega
          have h2 : l ^ k + k ≤ l ^ k * l ^ k := by nlinarith
          have h3 : 2 * l + 2 ≤ l ^ 3 := by nlinarith [Nat.mul_le_mul hl hl, Nat.mul_le_mul (Nat.mul_le_mul hl hl) (le_refl l), pow_succ l 2, pow_two l]
          calc t ≤ _ := h0
            _ ≤ (l ^ k * l ^ k) * l ^ 3 := Nat.mul_le_mul h2 h3
            _ = l ^ (k + k + 3) := by rw [pow_add, pow_add]
            _ ≤ l ^ (4 * k + 4) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ _ := Nat.le_add_right _ _
      have sweep_P {Sym : Type} [Fintype Sym] (L : Lang Sym) (hL : SD L) : L ∈ CookPvsNP.P Sym := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_step_right sweepP_step_left sweepP_right sweepP_left
        classical
        obtain ⟨Γ, S, hΓ, hS, ι, f, g, s0, k, hk⟩ := hL
        obtain ⟨M, R, B, hq, hne, h1, h2, h3, h4, h5⟩ := sweepP_machine ι f g s0
        have main : ∀ w : List Sym, ∃ t ≤ w.length ^ (4 * k + 4) + (4 * k + 4), ∃ b : Bool,
            (M.run t (M.init (w.map Sum.inl))).state = (if b = true then M.qaccept else M.qreject) ∧
              (b = true ↔ w ∈ L) := by
          intro w
          obtain ⟨n, hn, b, hb, hbL⟩ := hk w
          obtain ⟨t, ht, hrun⟩ := sweepP_iter ι f g M R B hne h1 h2 h3 h4 h5 b w.length n s0
            (w.map Sum.inl) 0 0 (by simp) (by simpa [Function.comp_def] using hb)
          refine ⟨t, sweepP_bound _ _ _ _ hn ht, b, ?_, hbL⟩
          simpa [TM.init, hq] using hrun
        have hhalt : ∀ (c : Cfg (Sym ⊕ Γ) M.Q) (b : Bool),
            c.state = (if b = true then M.qaccept else M.qreject) → M.IsHalting c := by
          intro c b h
          cases b
          · exact Or.inr (by simpa using h)
          · exact Or.inl (by simpa using h)
        refine ⟨Sym ⊕ Γ, inferInstance, Function.Embedding.inl, M, 4 * k + 4, ?_, ?_⟩
        · intro w
          obtain ⟨t, ht, b, hb, -⟩ := main w
          have hh := hhalt _ _ hb
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
          have e : M.run (w.length ^ (4 * k + 4) + (4 * k + 4)) (M.init (w.map Sum.inl)) =
              M.run t (M.init (w.map Sum.inl)) := by
            rw [hd, sweepP_run_add, sweepP_run_halt M _ hh]
          show M.IsHalting (M.run _ (M.init (w.map Sum.inl)))
          rw [e]
          exact hh
        · intro w
          obtain ⟨t, ht, b, hb, hbL⟩ := main w
          have hh := hhalt _ _ hb
          rw [← hbL]
          constructor
          · intro hbt
            rw [if_pos hbt] at hb
            exact ⟨t, hb⟩
          · rintro ⟨n, hn⟩
            have hn' : (M.run n (M.init (w.map Sum.inl))).state = M.qaccept := hn
            have hh2 : M.IsHalting (M.run n (M.init (w.map Sum.inl))) := Or.inl hn'
            have e1 := sweepP_run_halt M _ hh n
            have e2 := sweepP_run_halt M _ hh2 t
            rw [← sweepP_run_add] at e1 e2
            rw [Nat.add_comm n t] at e2
            rw [e2] at e1
            rw [e1] at hn'
            rw [hn'] at hb
            cases b
            · exact absurd (by simpa using hb) M.accept_ne_reject
            · rfl
      have passRes_cons {S Γ : Type} (f : S → Γ → S × Γ) (s : S) (c : Γ) (u : List Γ) :
          passRes f s (c :: u) = ((passRes f (f s c).1 u).1, (f s c).2 :: (passRes f (f s c).1 u).2) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P
        have key : ∀ (u : List Γ) (s : S) (l : List Γ),
            u.foldl (fun p c => ((f p.1 c).1, p.2 ++ [(f p.1 c).2])) (s, l) =
              ((passRes f s u).1, l ++ (passRes f s u).2) := by
          intro u
          induction u with
          | nil => intro s l; simp [passRes]
          | cons d u ih =>
            intro s l
            have e : passRes f s (d :: u) =
                u.foldl (fun p c => ((f p.1 c).1, p.2 ++ [(f p.1 c).2])) ((f s d).1, [(f s d).2]) := by
              simp [passRes]
            rw [e, List.foldl_cons, ih, ih]
            simp
        have e : passRes f s (c :: u) =
            u.foldl (fun p c => ((f p.1 c).1, p.2 ++ [(f p.1 c).2])) ((f s c).1, [(f s c).2]) := by
          simp [passRes]
        rw [e, key]
        simp
      have passRes_nil {S Γ : Type} (f : S → Γ → S × Γ) (s : S) : passRes f s [] = (s, []) := rfl
      have swStep_inl {S Γ : Type} (f : S → Γ → S × Γ) (g : S → S ⊕ Bool) (s : S) (u : List Γ) :
          swStep f g (Sum.inl (s, u)) = match g (passRes f s u).1 with
            | Sum.inl s' => Sum.inl (s', (passRes f s u).2)
            | Sum.inr b => Sum.inr b := rfl
      have swStep_iter_inr {S Γ : Type} (f : S → Γ → S × Γ) (g : S → S ⊕ Bool) (b : Bool) (n : ℕ) :
          (swStep f g)^[n] (Sum.inr b) = Sum.inr b := Function.iterate_fixed rfl n
      have swStep_iter_succ {S Γ : Type} (f : S → Γ → S × Γ) (g : S → S ⊕ Bool) (s : S) (u : List Γ)
          (n : ℕ) : (swStep f g)^[n + 1] (Sum.inl (s, u)) = match g (passRes f s u).1 with
            | Sum.inl s' => (swStep f g)^[n] (Sum.inl (s', (passRes f s u).2))
            | Sum.inr b => Sum.inr b := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil
        rw [Function.iterate_succ_apply, swStep_inl]
        rcases g (passRes f s u).1 with s' | b
        · rfl
        · exact swStep_iter_inr f g b n
      have SD_inter {Sym : Type} (L₁ L₂ : Lang Sym) (h1 : SD L₁) (h2 : SD L₂) : SD (L₁ ∩ L₂) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P swStep_inl swStep_iter_inr
        classical
        obtain ⟨Γ₁, S₁, _, _, ι₁, f₁, g₁, s₁, k₁, H₁⟩ := h1
        obtain ⟨Γ₂, S₂, _, _, ι₂, f₂, g₂, s₂, k₂, H₂⟩ := h2
        let f : S₁ ⊕ S₂ → Γ₁ × Γ₂ → (S₁ ⊕ S₂) × (Γ₁ × Γ₂) := fun s c =>
          Sum.elim (fun s => (Sum.inl (f₁ s c.1).1, ((f₁ s c.1).2, c.2)))
            (fun s => (Sum.inr (f₂ s c.2).1, (c.1, (f₂ s c.2).2))) s
        let g : S₁ ⊕ S₂ → (S₁ ⊕ S₂) ⊕ Bool := fun s =>
          Sum.elim (fun s => Sum.elim (fun s' => Sum.inl (Sum.inl s'))
              (fun b => if b = true then Sum.inl (Sum.inr s₂) else Sum.inr false) (g₁ s))
            (fun s => Sum.elim (fun s' => Sum.inl (Sum.inr s')) (fun b => Sum.inr b) (g₂ s)) s
        have pass1 : ∀ (u : List (Γ₁ × Γ₂)) (s : S₁),
            (passRes f (Sum.inl s) u).1 = Sum.inl (passRes f₁ s (u.map Prod.fst)).1 ∧
            (passRes f (Sum.inl s) u).2.map Prod.fst = (passRes f₁ s (u.map Prod.fst)).2 ∧
            (passRes f (Sum.inl s) u).2.map Prod.snd = u.map Prod.snd := by
          intro u
          induction u with
          | nil => intro s; simp [passRes_nil]
          | cons c u ih =>
            intro s
            obtain ⟨e1, e2, e3⟩ := ih (f₁ s c.1).1
            have hf : f (Sum.inl s) c = (Sum.inl (f₁ s c.1).1, ((f₁ s c.1).2, c.2)) := rfl
            simp only [passRes_cons, List.map_cons, hf]
            exact ⟨e1, by rw [e2], by rw [e3]⟩
        have pass2 : ∀ (u : List (Γ₁ × Γ₂)) (s : S₂),
            (passRes f (Sum.inr s) u).1 = Sum.inr (passRes f₂ s (u.map Prod.snd)).1 ∧
            (passRes f (Sum.inr s) u).2.map Prod.snd = (passRes f₂ s (u.map Prod.snd)).2 := by
          intro u
          induction u with
          | nil => intro s; simp [passRes_nil]
          | cons c u ih =>
            intro s
            obtain ⟨e1, e2⟩ := ih (f₂ s c.2).1
            have hf : f (Sum.inr s) c = (Sum.inr (f₂ s c.2).1, (c.1, (f₂ s c.2).2)) := rfl
            simp only [passRes_cons, List.map_cons, hf]
            exact ⟨e1, by rw [e2]⟩
        have run1 : ∀ (n : ℕ) (u : List (Γ₁ × Γ₂)) (s : S₁) (b : Bool),
            (swStep f₁ g₁)^[n] (Sum.inl (s, u.map Prod.fst)) = Sum.inr b →
            ∃ m, m ≤ n ∧ ∃ u' : List (Γ₁ × Γ₂), u'.map Prod.snd = u.map Prod.snd ∧
              (swStep f g)^[m] (Sum.inl (Sum.inl s, u)) =
                if b = true then Sum.inl (Sum.inr s₂, u') else Sum.inr false := by
          intro n
          induction n with
          | zero => intro u s b h; simp at h
          | succ n ih =>
            intro u s b h
            obtain ⟨e1, e2, e3⟩ := pass1 u s
            rw [swStep_iter_succ, ← e2] at h
            rcases hg : g₁ (passRes f₁ s (u.map Prod.fst)).1 with s' | b'
            · rw [hg] at h
              obtain ⟨m, hm, u', hu', hr⟩ := ih _ _ _ h
              refine ⟨m + 1, by omega, u', hu'.trans e3, ?_⟩
              have hg' : g (passRes f (Sum.inl s) u).1 = Sum.inl (Sum.inl s') := by
                rw [e1]; simp [g, hg]
              rw [swStep_iter_succ, hg']
              exact hr
            · rw [hg] at h
              have hb : b' = b := by simpa using h
              subst hb
              refine ⟨1, by omega, _, e3, ?_⟩
              have hg' : g (passRes f (Sum.inl s) u).1 =
                  if b' = true then Sum.inl (Sum.inr s₂) else Sum.inr false := by
                rw [e1]; simp [g, hg]
              rw [← Nat.zero_add 1, swStep_iter_succ, hg']
              cases b' <;> simp
        have run2 : ∀ (n : ℕ) (u : List (Γ₁ × Γ₂)) (s : S₂) (b : Bool),
            (swStep f₂ g₂)^[n] (Sum.inl (s, u.map Prod.snd)) = Sum.inr b →
              (swStep f g)^[n] (Sum.inl (Sum.inr s, u)) = Sum.inr b := by
          intro n
          induction n with
          | zero => intro u s b h; simp at h
          | succ n ih =>
            intro u s b h
            obtain ⟨e1, e2⟩ := pass2 u s
            rw [swStep_iter_succ, ← e2] at h
            rw [swStep_iter_succ]
            rcases hg : g₂ (passRes f₂ s (u.map Prod.snd)).1 with s' | b'
            · rw [hg] at h
              have hg' : g (passRes f (Sum.inr s) u).1 = Sum.inl (Sum.inr s') := by
                rw [e1]; simp [g, hg]
              rw [hg']
              exact ih _ _ _ h
            · rw [hg] at h
              have hg' : g (passRes f (Sum.inr s) u).1 = Sum.inr b' := by
                rw [e1]; simp [g, hg]
              rw [hg']
              simpa using h
        have bound : ∀ L : ℕ, (L ^ k₁ + k₁) + (L ^ k₂ + k₂) ≤ L ^ (k₁ + k₂ + 2) + (k₁ + k₂ + 2) := by
          intro L
          rcases Nat.lt_or_ge L 2 with hL | hL
          · have a1 : L ^ k₁ ≤ 1 := by
              calc L ^ k₁ ≤ 1 ^ k₁ := Nat.pow_le_pow_left (by omega) _
                _ = 1 := one_pow _
            have a2 : L ^ k₂ ≤ 1 := by
              calc L ^ k₂ ≤ 1 ^ k₂ := Nat.pow_le_pow_left (by omega) _
                _ = 1 := one_pow _
            omega
          · have a1 : L ^ k₁ ≤ L ^ (k₁ + k₂) := Nat.pow_le_pow_right (by omega) (by omega)
            have a2 : L ^ k₂ ≤ L ^ (k₁ + k₂) := Nat.pow_le_pow_right (by omega) (by omega)
            have a3 : L ^ (k₁ + k₂ + 2) = L ^ (k₁ + k₂) * L ^ 2 := pow_add _ _ _
            have a4 : L ^ (k₁ + k₂) * 2 ≤ L ^ (k₁ + k₂) * L ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
            omega
        refine ⟨Γ₁ × Γ₂, S₁ ⊕ S₂, inferInstance, inferInstance, fun c => (ι₁ c, ι₂ c), f, g,
          Sum.inl s₁, k₁ + k₂ + 2, ?_⟩
        intro u
        obtain ⟨n₁, hn₁, b₁, hr₁, hb₁⟩ := H₁ u
        obtain ⟨n₂, hn₂, b₂, hr₂, hb₂⟩ := H₂ u
        have hfst : (u.map fun c => (ι₁ c, ι₂ c)).map Prod.fst = u.map ι₁ := by simp
        have hsnd : (u.map fun c => (ι₁ c, ι₂ c)).map Prod.snd = u.map ι₂ := by simp
        rw [← hfst] at hr₁
        rw [← hsnd] at hr₂
        obtain ⟨m, hm, u', hu', hr⟩ := run1 _ _ _ _ hr₁
        have hB := bound u.length
        cases b₁ with
        | false =>
          refine ⟨m, by omega, false, by simpa using hr, ?_⟩
          have : u ∉ L₁ := fun h => by simpa using hb₁.2 h
          constructor
          · intro h; cases h
          · intro h; exact absurd h.1 this
        | true =>
          rw [← hu'] at hr₂
          refine ⟨n₂ + m, by omega, b₂, ?_, ?_⟩
          · rw [Function.iterate_add_apply, hr]
            simpa using run2 _ _ _ _ hr₂
          · rw [hb₂]
            exact ⟨fun h => ⟨hb₁.1 rfl, h⟩, fun h => h.2⟩
      have SD_regular {Sym : Type} {σ : Type} [Fintype σ] (δ : σ → Sym → σ) (s0 : σ) (acc : σ → Bool)
          [Fintype Sym] : SD {u : List Sym | acc (u.foldl δ s0) = true} := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_nil swStep_inl swStep_iter_inr SD_inter
        let f : σ → Sym → σ × Sym := fun s c => (δ s c, c)
        have pass : ∀ (u : List Sym) (s : σ), (passRes f s u).1 = u.foldl δ s := by
          intro u
          induction u with
          | nil => intro s; rfl
          | cons c u ih => intro s; rw [passRes_cons]; exact ih _
        refine ⟨Sym, σ, inferInstance, inferInstance, id, f, fun s => Sum.inr (acc s), s0, 1, ?_⟩
        intro u
        refine ⟨1, by omega, acc (u.foldl δ s0), ?_, Iff.rfl⟩
        have key : (swStep f (fun s => Sum.inr (acc s)))^[1] (Sum.inl (s0, u.map id)) =
            Sum.inr (acc (passRes f s0 (u.map id)).1) :=
          swStep_iter_succ f (fun s => Sum.inr (acc s)) s0 (u.map id) 0
        refine key.trans ?_
        rw [pass, List.map_id]
      have SD_match {Sym B : Type} [Fintype Sym] [Fintype B] [DecidableEq B] (h1 h2 : Sym → Option B) :
          SD {u : List Sym | u.filterMap h1 = u.filterMap h2} := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P swStep_inl swStep_iter_inr SD_inter SD_regular
        classical
        let st : Option B → Option B → Bool → Option B × Bool := fun x o m =>
          if m = false ∧ x = none ∧ o ≠ none then (o, true) else (x, m)
        let f : Option B × Option B → Sym × Bool × Bool → (Option B × Option B) × (Sym × Bool × Bool) :=
          fun s c => (((st s.1 (h1 c.1) c.2.1).1, (st s.2 (h2 c.1) c.2.2).1),
            (c.1, (st s.1 (h1 c.1) c.2.1).2, (st s.2 (h2 c.1) c.2.2).2))
        let g : Option B × Option B → (Option B × Option B) ⊕ Bool := fun s =>
          if s.1 = s.2 then (if s.1 = none then Sum.inr true else Sum.inl (none, none)) else Sum.inr false
        let r1 : List (Sym × Bool × Bool) → List B :=
          fun u => u.filterMap (fun c => if c.2.1 = true then none else h1 c.1)
        let r2 : List (Sym × Bool × Bool) → List B :=
          fun u => u.filterMap (fun c => if c.2.2 = true then none else h2 c.1)
        have p1 : ∀ (u : List (Sym × Bool × Bool)) (x y : Option B),
            (passRes f (x, y) u).1.1 = x.or (r1 u).head? ∧
            r1 (passRes f (x, y) u).2 = if x = none then (r1 u).tail else r1 u := by
          intro u
          induction u with
          | nil => intro x y; simp [passRes_nil, r1]
          | cons c u ih =>
            intro x y
            obtain ⟨c, m1, m2⟩ := c
            obtain ⟨e1, e2⟩ := ih (st x (h1 c) m1).1 (st y (h2 c) m2).1
            rw [passRes_cons]
            have hf : f (x, y) (c, m1, m2) = (((st x (h1 c) m1).1, (st y (h2 c) m2).1),
              (c, (st x (h1 c) m1).2, (st y (h2 c) m2).2)) := rfl
            rw [hf]
            refine ⟨e1.trans ?_, ?_⟩
            · cases m1 <;> cases x <;> rcases hh : h1 c with _ | b <;> simp [st, r1, hh]
            · have hc : ∀ (a : Sym × Bool × Bool) (l : List (Sym × Bool × Bool)), r1 (a :: l) =
                  (if a.2.1 = true then none else h1 a.1).toList ++ r1 l := by
                intro a l
                simp only [r1, List.filterMap_cons]
                rcases (if a.2.1 = true then none else h1 a.1) with _ | b <;> simp
              simp only [hc, e2]
              cases m1 <;> cases x <;> rcases hh : h1 c with _ | b <;> simp [st]
        have p2 : ∀ (u : List (Sym × Bool × Bool)) (x y : Option B),
            (passRes f (x, y) u).1.2 = y.or (r2 u).head? ∧
            r2 (passRes f (x, y) u).2 = if y = none then (r2 u).tail else r2 u := by
          intro u
          induction u with
          | nil => intro x y; simp [passRes_nil, r2]
          | cons c u ih =>
            intro x y
            obtain ⟨c, m1, m2⟩ := c
            obtain ⟨e1, e2⟩ := ih (st x (h1 c) m1).1 (st y (h2 c) m2).1
            rw [passRes_cons]
            have hf : f (x, y) (c, m1, m2) = (((st x (h1 c) m1).1, (st y (h2 c) m2).1),
              (c, (st x (h1 c) m1).2, (st y (h2 c) m2).2)) := rfl
            rw [hf]
            refine ⟨e1.trans ?_, ?_⟩
            · cases m2 <;> cases y <;> rcases hh : h2 c with _ | b <;> simp [st, r2, hh]
            · have hc : ∀ (a : Sym × Bool × Bool) (l : List (Sym × Bool × Bool)), r2 (a :: l) =
                  (if a.2.2 = true then none else h2 a.1).toList ++ r2 l := by
                intro a l
                simp only [r2, List.filterMap_cons]
                rcases (if a.2.2 = true then none else h2 a.1) with _ | b <;> simp
              simp only [hc, e2]
              cases m2 <;> cases y <;> rcases hh : h2 c with _ | b <;> simp [st]
        have main : ∀ (n : ℕ) (u : List (Sym × Bool × Bool)), (r1 u).length ≤ n →
            ∃ m, m ≤ n + 1 ∧ ∃ b : Bool, (swStep f g)^[m] (Sum.inl ((none, none), u)) = Sum.inr b ∧
              (b = true ↔ r1 u = r2 u) := by
          intro n
          induction n with
          | zero =>
            intro u hu
            have hr : r1 u = [] := List.length_eq_zero_iff.1 (by omega)
            have q1 := (p1 u none none).1
            have q2 := (p2 u none none).1
            refine ⟨0 + 1, le_rfl, decide (r1 u = r2 u), ?_, by simp⟩
            rw [swStep_iter_succ]
            rw [hr] at q1 ⊢
            rcases h2' : r2 u with _ | ⟨b, l⟩
            · rw [h2'] at q2
              have : g (passRes f (none, none) u).1 = Sum.inr true := by
                simp only [g, q1, q2]; simp
              rw [this]; simp
            · rw [h2'] at q2
              have : g (passRes f (none, none) u).1 = Sum.inr false := by
                simp only [g, q1, q2]; simp
              rw [this]; simp
          | succ n ih =>
            intro u hu
            obtain ⟨q1, t1⟩ := p1 u none none
            obtain ⟨q2, t2⟩ := p2 u none none
            rw [if_pos rfl] at t1 t2
            by_cases hh : (r1 u).head? = (r2 u).head?
            · rcases h1' : r1 u with _ | ⟨a, l1⟩
              · rcases h2' : r2 u with _ | ⟨b, l2⟩
                · refine ⟨0 + 1, by omega, true, ?_, by simp⟩
                  have : g (passRes f (none, none) u).1 = Sum.inr true := by
                    simp only [g, q1, q2, h1', h2']; simp
                  rw [swStep_iter_succ, this]
                · rw [h1', h2'] at hh; simp at hh
              · rcases h2' : r2 u with _ | ⟨b, l2⟩
                · rw [h1', h2'] at hh; simp at hh
                · rw [h1', h2'] at hh
                  have hab : a = b := by simpa using hh
                  subst hab
                  rw [h1'] at t1 hu
                  rw [h2'] at t2
                  obtain ⟨m, hm, b, hr, hb⟩ := ih (passRes f (none, none) u).2 (by
                    rw [t1]; simp only [List.length_cons] at hu; simp only [List.tail_cons]; omega)
                  refine ⟨m + 1, by omega, b, ?_, ?_⟩
                  · have : g (passRes f (none, none) u).1 = Sum.inl (none, none) := by
                      simp only [g, q1, q2, h1', h2']; simp
                    rw [swStep_iter_succ, this]
                    exact hr
                  · rw [hb, t1, t2]; simp
            · refine ⟨0 + 1, by omega, false, ?_, ?_⟩
              · have : g (passRes f (none, none) u).1 = Sum.inr false := by
                  simp only [g, q1, q2, Option.none_or, if_neg hh]
                rw [swStep_iter_succ, this]
              · constructor
                · intro h; cases h
                · intro h; exact absurd (by rw [h]) hh
        refine ⟨Sym × Bool × Bool, Option B × Option B, inferInstance, inferInstance,
          fun c => (c, false, false), f, g, (none, none), 1, ?_⟩
        intro u
        have e1 : r1 (u.map fun c => (c, false, false)) = u.filterMap h1 := by
          simp [r1, List.filterMap_map]
        have e2 : r2 (u.map fun c => (c, false, false)) = u.filterMap h2 := by
          simp [r2, List.filterMap_map]
        obtain ⟨m, hm, b, hr, hb⟩ := main u.length (u.map fun c => (c, false, false)) (by
          rw [e1]; exact List.length_filterMap_le _ _)
        refine ⟨m, by rw [pow_one]; exact hm, b, hr, ?_⟩
        rw [hb, e1, e2]
        exact Iff.rfl
      let A3fmt {Col T Q : Type} (s : Fin 4) (c : (Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q))))) : Fin 4 :=
        match c with
        | none => if s = 0 then 1 else 3
        | some (Sum.inl _) => if s = 0 then 0 else 3
        | some (Sum.inr (Sum.inl _)) => if s = 1 ∨ s = 2 then 2 else 3
        | some (Sum.inr (Sum.inr _)) => if s = 1 ∨ s = 2 then 1 else 3
      let A3f {Col T Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool)
          (s : (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4)))) (c : (Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q))))) : (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4))) × (Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q)))) :=
        match s with
        | Sum.inl s => (Sum.inl (A3fmt s c), c)
        | Sum.inr (Sum.inl (x, a, seen, any, ok)) =>
          (match c with
           | some (Sum.inr (Sum.inl (y, m))) =>
              (Sum.inr (Sum.inl (if m then x else x.or (some y), a, seen, any, ok)), some (Sum.inr (Sum.inl (y, m))))
           | some (Sum.inr (Sum.inr (t, d, q))) =>
              (Sum.inr (Sum.inl (none, if d || seen then a else x, seen || !d, any || x.isSome, ok && acc q)),
                some (Sum.inr (Sum.inr (t, d, q))))
           | c => (Sum.inr (Sum.inl (x, a, seen, any, ok)), c))
        | Sum.inr (Sum.inr (Sum.inl (x, a))) =>
          (match c with
           | some (Sum.inr (Sum.inl (y, m))) =>
              (Sum.inr (Sum.inr (Sum.inl (if m then x else x.or (some y), a))),
                some (Sum.inr (Sum.inl (y, m || x.isNone))))
           | some (Sum.inr (Sum.inr (t, d, q))) =>
              (Sum.inr (Sum.inr (Sum.inl (none, a))), some (Sum.inr (Sum.inr (t, d, δ q a x))))
           | c => (Sum.inr (Sum.inr (Sum.inl (x, a))), c))
        | Sum.inr (Sum.inr (Sum.inr r)) =>
          (match c with
           | some (Sum.inr (Sum.inl (y, _))) =>
              (Sum.inr (Sum.inr (Sum.inr r)), some (Sum.inr (Sum.inl (y, false))))
           | some (Sum.inr (Sum.inr (t, d, _))) =>
              (Sum.inr (Sum.inr (Sum.inr (if d then r else if r = 0 then 1 else if r = 1 then 2 else 3))),
                some (Sum.inr (Sum.inr (t, d || decide (r = 0), q0 (!d && decide (r = 2))))))
           | c => (Sum.inr (Sum.inr (Sum.inr r)), c))
      let A3g {Col : Type} (s : (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4)))) : (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4))) ⊕ Bool :=
        match s with
        | Sum.inl s => if s = 1 then Sum.inl (Sum.inr (Sum.inr (Sum.inr 1))) else Sum.inr false
        | Sum.inr (Sum.inl (_, a, _, any, ok)) =>
            if any then Sum.inl (Sum.inr (Sum.inr (Sum.inl (none, a))))
            else if ok then Sum.inl (Sum.inr (Sum.inr (Sum.inr 0))) else Sum.inr false
        | Sum.inr (Sum.inr (Sum.inl _)) => Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)))
        | Sum.inr (Sum.inr (Sum.inr r)) =>
            if r = 0 ∨ r = 1 then Sum.inr true else Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)))
      let A3iota {Col T Q : Type} (q0 : Bool → Q) (c : Option (BSym ⊕ (Col ⊕ T))) : (Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q)))) :=
        match c with
        | none => none
        | some (Sum.inl b) => some (Sum.inl b)
        | some (Sum.inr (Sum.inl y)) => some (Sum.inr (Sum.inl (y, false)))
        | some (Sum.inr (Sum.inr t)) => some (Sum.inr (Sum.inr (t, false, q0 false)))
      let A3gr {Col T Q : Type} (r : List (Col × Bool) × T × Bool × Q) : List ((Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q))))) :=
        r.1.map (fun y => some (Sum.inr (Sum.inl y))) ++ [some (Sum.inr (Sum.inr r.2))]
      let A3Q {Col Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q)
          (a : List Col) (r : List Col) (e : Bool) (k : ℕ) : Q :=
        (List.range k).foldl (fun q t => δ q (a[t]?) (r[t]?)) (q0 e)
      let A3row {Col T Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q)
          (a : List Col) (k : ℕ) (r : (List Col × T) × Bool × Bool) : List (Col × Bool) × T × Bool × Q :=
        ((r.1.1.take k).map (fun y => (y, true)) ++ (r.1.1.drop k).map (fun y => (y, false)),
          r.1.2, r.2.1, A3Q δ q0 a r.1.1 r.2.2 k)
      let A3ann {Col T : Type} (N : List (List Col × T)) : List ((List Col × T) × Bool × Bool) :=
        (N.take 1).map (fun r => (r, false, true)) ++ (N.drop 1).map (fun r => (r, false, false))
      let A3A {Col T : Type} (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) :
          List ((List Col × T) × Bool × Bool) :=
        P.map (fun r => (r, true, false)) ++ (cur, false, false) :: A3ann N
      have A3_pass_nil {S Γ : Type} (f : S → Γ → S × Γ) (s : S) : passRes f s [] = (s, []) := rfl
      have A3_pass_aux {S Γ : Type} (f : S → Γ → S × Γ) (u : List Γ) : ∀ (s : S) (l : List Γ),
          u.foldl (fun p c => ((f p.1 c).1, p.2 ++ [(f p.1 c).2])) (s, l)
            = ((passRes f s u).1, l ++ (passRes f s u).2) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil
        induction u with
        | nil => intro s l; simp [passRes]
        | cons c u ih =>
          intro s l
          have h : passRes f s (c :: u) = ((passRes f (f s c).1 u).1, [(f s c).2] ++ (passRes f (f s c).1 u).2) := by
            have := ih (f s c).1 [(f s c).2]
            simpa [passRes] using this
          rw [h]
          simp only [List.foldl_cons, ih]
          simp
      have A3_pass_cons {S Γ : Type} (f : S → Γ → S × Γ) (s : S) (c : Γ) (u : List Γ) :
          passRes f s (c :: u) = ((passRes f (f s c).1 u).1, (f s c).2 :: (passRes f (f s c).1 u).2) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil
        have := A3_pass_aux f u (f s c).1 [(f s c).2]
        simpa [passRes] using this
      have A3_pass_append {S Γ : Type} (f : S → Γ → S × Γ) (s : S) (u v : List Γ) :
          passRes f s (u ++ v) = ((passRes f (passRes f s u).1 v).1,
            (passRes f s u).2 ++ (passRes f (passRes f s u).1 v).2) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_cons
        have := A3_pass_aux f v (passRes f s u).1 (passRes f s u).2
        rw [← this]
        simp [passRes, List.foldl_append]
      have A3_pass_comp {S Γ : Type} (f : S → Γ → S × Γ) {s s1 s2 : S} {u v u' v' : List Γ}
          (h1 : passRes f s u = (s1, u')) (h2 : passRes f s1 v = (s2, v')) :
          passRes f s (u ++ v) = (s2, u' ++ v') := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons
        rw [A3_pass_append, h1]; simp [h2]
      have A3_pre {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (s : (Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4))
          (w : List BSym) :
          passRes (A3f (T := T) δ q0 acc) (Sum.inr s) (w.map (some ∘ Sum.inl) ++ [none])
            = (Sum.inr s, w.map (some ∘ Sum.inl) ++ [none]) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_aux A3_pass_append A3_pass_comp
        induction w with
        | nil =>
          obtain ⟨x, a, b, c, d⟩ | ⟨⟨x, a⟩ | r⟩ := s <;> simp [A3_pass_cons, A3_pass_nil, A3f]
        | cons c w ih =>
          have h : A3f (T := T) δ q0 acc (Sum.inr s) (some (Sum.inl c)) = (Sum.inr s, some (Sum.inl c)) := by
            obtain ⟨x, a, b, c, d⟩ | ⟨⟨x, a⟩ | r⟩ := s <;> rfl
          simp only [List.map_cons, List.cons_append, A3_pass_cons, Function.comp_apply, h]
          rw [ih]
      have A3_fmt {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (u : List ((Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q)))))) : ∀ s, passRes (A3f δ q0 acc) (Sum.inl s) u
          = (Sum.inl (u.foldl A3fmt s), u) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_append A3_pass_comp A3_pre
        induction u with
        | nil => intro s; rfl
        | cons c u ih =>
          intro s
          have h : A3f δ q0 acc (Sum.inl s) c = (Sum.inl (A3fmt s c), c) := rfl
          rw [A3_pass_cons, h]
          dsimp only
          rw [ih]
          rfl
      have A3_R_row {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (c : Fin 4) (r : List (Col × Bool) × T × Bool × Q) :
          passRes (A3f δ q0 acc) (Sum.inr (Sum.inr (Sum.inr c))) (A3gr r)
            = (Sum.inr (Sum.inr (Sum.inr (if r.2.2.1 then c else if c = 0 then 1 else if c = 1 then 2 else 3))),
               A3gr (r.1.map (fun y => (y.1, false)), r.2.1, r.2.2.1 || decide (c = 0),
                 q0 (!r.2.2.1 && decide (c = 2)))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_aux A3_pass_append A3_pre A3_fmt
        obtain ⟨l, t, d, q⟩ := r
        unfold A3gr
        refine A3_pass_comp _ (s1 := Sum.inr (Sum.inr (Sum.inr c))) ?_ ?_
        · induction l with
          | nil => rfl
          | cons y l ih =>
            simp only [List.map_cons, A3_pass_cons, A3f]
            simp only at ih
            rw [ih]
        · simp [A3_pass_cons, A3_pass_nil, A3f]
      have A3_row0 {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (a : List Col) (r : (List Col × T) × Bool × Bool) (a' : List Col) (k : ℕ)
          (d : Bool) (e : Bool) :
          ((((A3row δ q0 a k r).1.map (fun y => (y.1, false)), (A3row δ q0 a k r).2.1, d, q0 e) :
            List (Col × Bool) × T × Bool × Q)) = A3row δ q0 a' 0 (r.1, d, e) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row
        simp only [A3row, A3Q, List.map_append, List.map_map, Function.comp_def, List.take_zero, List.map_nil,
          List.drop_zero, List.nil_append, List.range_zero, List.foldl_nil]
        rw [← List.map_append, List.take_append_drop]
      have A3_R_inert {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (c : Fin 4) (hc : c ≠ 2) (a a' : List Col) (k : ℕ) (d : Bool) (hd : d = true ∨ c = 3)
          (L : List ((List Col × T) × Bool × Bool)) (hL : ∀ r ∈ L, r.2.1 = d) :
          passRes (A3f δ q0 acc) (Sum.inr (Sum.inr (Sum.inr c))) (L.flatMap (fun r => A3gr (A3row δ q0 a k r)))
            = (Sum.inr (Sum.inr (Sum.inr c)),
              (L.map (fun r => (r.1, d, false))).flatMap (fun r => A3gr (A3row δ q0 a' 0 r))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pre A3_fmt
        induction L with
        | nil => rfl
        | cons r L ih =>
          simp only [List.flatMap_cons, List.map_cons]
          refine A3_pass_comp _ (s1 := Sum.inr (Sum.inr (Sum.inr c))) ?_
            (ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)))
          have h := hL r (by simp)
          have h2 : (A3row δ q0 a k r).2.2.1 = d := h
          rw [A3_R_row, h2, A3_row0 (a' := a')]
          rcases hd with rfl | rfl
          · simp [hc]
          · cases d <;> simp
      have A3_R_tail {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (a a' : List Col) (k : ℕ) (r : (List Col × T) × Bool × Bool)
          (L : List ((List Col × T) × Bool × Bool)) (hr : r.2.1 = false) (hL : ∀ r ∈ L, r.2.1 = false) :
          ∃ c : Fin 4, passRes (A3f δ q0 acc) (Sum.inr (Sum.inr (Sum.inr 1)))
              ((r :: L).flatMap (fun r => A3gr (A3row δ q0 a k r)))
            = (Sum.inr (Sum.inr (Sum.inr c)), (((r.1, false, false) :: A3ann (L.map (·.1))) :
                List ((List Col × T) × Bool × Bool)).flatMap (fun r => A3gr (A3row δ q0 a' 0 r)))
            ∧ (c = 2 ∨ c = 3) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pre A3_fmt
        have h2 : (A3row δ q0 a k r).2.2.1 = false := hr
        rcases L with _ | ⟨r', L⟩
        · refine ⟨2, ?_, by simp⟩
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, A3ann, List.map_nil, List.take_nil, List.drop_nil]
          rw [A3_R_row, h2, A3_row0 (a' := a')]
          simp
        · have h2' : (A3row δ q0 a k r').2.2.1 = false := hL r' (by simp)
          refine ⟨3, ?_, by simp⟩
          simp only [List.flatMap_cons, A3ann, List.map_cons, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            List.drop_zero, List.map_nil, List.nil_append, List.cons_append]
          refine A3_pass_comp _ (s1 := Sum.inr (Sum.inr (Sum.inr 2))) ?_
            (A3_pass_comp _ (s1 := Sum.inr (Sum.inr (Sum.inr 3))) ?_ ?_)
          · rw [A3_R_row, h2, A3_row0 (a' := a')]
            simp
          · rw [A3_R_row, h2', A3_row0 (a' := a')]
            simp
          · have := A3_R_inert δ q0 acc 3 (by decide) a a' k false (Or.inr rfl) L
              (fun x hx => hL x (by simp [hx]))
            rw [this]
            simp [List.map_map, Function.comp_def]
      have A3_L_row {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (a0 : List Col) (k : ℕ) (r : (List Col × T) × Bool × Bool)
          (a : Option Col) (seen any ok : Bool) :
          passRes (A3f δ q0 acc) (Sum.inr (Sum.inl (none, a, seen, any, ok))) (A3gr (A3row δ q0 a0 k r))
            = (Sum.inr (Sum.inl (none, if r.2.1 || seen then a else r.1.1[k]?, seen || !r.2.1,
                any || (r.1.1[k]?).isSome, ok && acc (A3Q δ q0 a0 r.1.1 r.2.2 k))),
               A3gr (A3row δ q0 a0 k r)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_aux A3_pass_append A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail
        obtain ⟨⟨l, t⟩, d, e⟩ := r
        have hU : ∀ l : List Col, passRes (A3f (T := T) δ q0 acc) (Sum.inr (Sum.inl (none, a, seen, any, ok)))
            ((l.map (fun y => (y, true))).map (fun y => some (Sum.inr (Sum.inl y))))
            = (Sum.inr (Sum.inl (none, a, seen, any, ok)), (l.map (fun y => (y, true))).map (fun y => some (Sum.inr (Sum.inl y)))) := by
          intro l
          induction l with
          | nil => rfl
          | cons y l ih => simp only [List.map_cons, A3_pass_cons, A3f, if_true]; rw [ih]
        have hF : ∀ (l : List Col) x, passRes (A3f (T := T) δ q0 acc) (Sum.inr (Sum.inl (x, a, seen, any, ok)))
            ((l.map (fun y => (y, false))).map (fun y => some (Sum.inr (Sum.inl y))))
            = (Sum.inr (Sum.inl (x.or l.head?, a, seen, any, ok)), (l.map (fun y => (y, false))).map (fun y => some (Sum.inr (Sum.inl y)))) := by
          intro l
          induction l with
          | nil => intro x; simp [A3_pass_nil]
          | cons y l ih =>
            intro x
            simp only [List.map_cons, A3_pass_cons, A3f, Bool.false_eq_true, if_false]; rw [ih]
            cases x <;> simp
        simp only [A3gr, A3row, List.map_append]
        refine A3_pass_comp _ (A3_pass_comp _ (hU _) (hF _ _)) ?_
        simp [A3_pass_cons, A3_pass_nil, A3f]
      have A3_L_inert {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (a0 : List Col) (k : ℕ) (a : Option Col) (seen d : Bool) (h : (d || seen) = true)
          (L : List ((List Col × T) × Bool × Bool)) (hL : ∀ r ∈ L, r.2.1 = d) : ∀ (any ok : Bool),
          passRes (A3f δ q0 acc) (Sum.inr (Sum.inl (none, a, seen, any, ok)))
              (L.flatMap (fun r => A3gr (A3row δ q0 a0 k r)))
            = (Sum.inr (Sum.inl (none, a, seen, any || L.any (fun r => (r.1.1[k]?).isSome),
                ok && L.all (fun r => acc (A3Q δ q0 a0 r.1.1 r.2.2 k)))),
               L.flatMap (fun r => A3gr (A3row δ q0 a0 k r))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_aux A3_pass_cons A3_pass_append A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail
        induction L with
        | nil => intro any ok; simp [A3_pass_nil]
        | cons r L ih =>
          intro any ok
          have h1 := hL r (by simp)
          simp only [List.flatMap_cons, List.any_cons, List.all_cons]
          refine A3_pass_comp _ (A3_L_row δ q0 acc a0 k r a seen any ok) ?_
          rw [h1, h]
          have h3 : (seen || !d) = seen := by revert h; cases d <;> cases seen <;> simp
          rw [h3]
          have := ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) (any || (r.1.1[k]?).isSome)
            (ok && acc (A3Q δ q0 a0 r.1.1 r.2.2 k))
          simp only [if_true]
          rw [this, Bool.or_assoc, Bool.and_assoc]
      have A3_U_row {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (a0 : List Col) (k : ℕ) (r : (List Col × T) × Bool × Bool) :
          passRes (A3f δ q0 acc) (Sum.inr (Sum.inr (Sum.inl (none, a0[k]?)))) (A3gr (A3row δ q0 a0 k r))
            = (Sum.inr (Sum.inr (Sum.inl (none, a0[k]?))), A3gr (A3row δ q0 a0 (k+1) r)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_aux A3_pass_append A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert
        obtain ⟨⟨l, t⟩, d, e⟩ := r
        generalize ha : a0[k]? = a
        have hU : ∀ l : List Col, passRes (A3f (T := T) δ q0 acc) (Sum.inr (Sum.inr (Sum.inl (none, a))))
            ((l.map (fun y => (y, true))).map (fun y => some (Sum.inr (Sum.inl y))))
            = (Sum.inr (Sum.inr (Sum.inl (none, a))), (l.map (fun y => (y, true))).map (fun y => some (Sum.inr (Sum.inl y)))) := by
          intro l
          induction l with
          | nil => rfl
          | cons y l ih => simp only [List.map_cons, A3_pass_cons, A3f, if_true, Bool.true_or]; rw [ih]
        have hF : ∀ (l : List Col) z, passRes (A3f (T := T) δ q0 acc) (Sum.inr (Sum.inr (Sum.inl (some z, a))))
            ((l.map (fun y => (y, false))).map (fun y => some (Sum.inr (Sum.inl y))))
            = (Sum.inr (Sum.inr (Sum.inl (some z, a))), (l.map (fun y => (y, false))).map (fun y => some (Sum.inr (Sum.inl y)))) := by
          intro l z
          induction l with
          | nil => rfl
          | cons y l ih =>
            simp only [List.map_cons, A3_pass_cons, A3f, Bool.false_eq_true, if_false, Option.some_or,
              Option.isNone_some, Bool.or_false]; rw [ih]
        have hD : passRes (A3f (T := T) δ q0 acc) (Sum.inr (Sum.inr (Sum.inl (none, a))))
            (((l.drop k).map (fun y => (y, false))).map (fun y => some (Sum.inr (Sum.inl y))))
            = (Sum.inr (Sum.inr (Sum.inl (l[k]?, a))),
              (((l[k]?).toList.map (fun y => (y, true))) ++ ((l.drop (k+1)).map (fun y => (y, false)))).map (fun y => some (Sum.inr (Sum.inl y)))) := by
          by_cases hk : k < l.length
          · rw [List.drop_eq_getElem_cons hk, List.getElem?_eq_getElem hk]
            simp only [List.map_cons, A3_pass_cons, A3f, Bool.false_eq_true, if_false, Option.none_or,
              Option.isNone_none, Bool.or_true]
            rw [hF]
            simp
          · have hk' : l.length ≤ k := by omega
            rw [List.drop_eq_nil_of_le hk', List.drop_eq_nil_of_le (by omega), List.getElem?_eq_none hk']
            simp [A3_pass_nil]
        have hT : l.take (k+1) = l.take k ++ (l[k]?).toList := by
          by_cases hk : k < l.length
          · rw [List.getElem?_eq_getElem hk]; simp
          · have hk' : l.length ≤ k := by omega
            rw [List.getElem?_eq_none hk', List.take_of_length_le hk', List.take_of_length_le (by omega)]
            simp
        have hQ : A3Q δ q0 a0 l e (k+1) = δ (A3Q δ q0 a0 l e k) a (l[k]?) := by
          simp [A3Q, List.range_succ, ha]
        have := A3_pass_comp _ (A3_pass_comp _ (hU (l.take k)) hD)
          (v := [some (Sum.inr (Sum.inr (t, d, A3Q δ q0 a0 l e k)))])
          (s2 := (Sum.inr (Sum.inr (Sum.inl (none, a)))))
          (v' := [some (Sum.inr (Sum.inr (t, d, A3Q δ q0 a0 l e (k+1))))]) (by
            simp [A3_pass_cons, A3_pass_nil, A3f, hQ])
        simp only [A3gr, A3row, List.map_append, hT]
        simp only [List.map_append] at this
        rw [this]
        simp
      have A3_U_rows {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (a0 : List Col) (k : ℕ) (L : List ((List Col × T) × Bool × Bool)) :
          passRes (A3f δ q0 acc) (Sum.inr (Sum.inr (Sum.inl (none, a0[k]?))))
              (L.flatMap (fun r => A3gr (A3row δ q0 a0 k r)))
            = (Sum.inr (Sum.inr (Sum.inl (none, a0[k]?))), L.flatMap (fun r => A3gr (A3row δ q0 a0 (k+1) r))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert
        induction L with
        | nil => rfl
        | cons r L ih =>
          simp only [List.flatMap_cons]
          exact A3_pass_comp _ (A3_U_row δ q0 acc a0 k r) ih
      let A3tape {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (w : List BSym) (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) (k : ℕ) :
          List ((Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q))))) :=
        (w.map (some ∘ Sum.inl) ++ [none]) ++ (A3A P cur N).flatMap (fun r => A3gr (A3row δ q0 cur.1 k r))
      have A3_sw  {S Γ : Type} (f : S → Γ → S × Γ) (g : S → S ⊕ Bool) {s s1 : S} {u u' : List Γ}
          (h : passRes f s u = (s1, u')) : swStep f g (Sum.inl (s, u)) =
            match g s1 with
            | Sum.inl s' => Sum.inl (s', u')
            | Sum.inr b => Sum.inr b := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows
        simp [swStep, h]
      have A3_step_L {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) (k : ℕ) :
          swStep (A3f δ q0 acc) A3g (Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)), A3tape δ q0 w P cur N k))
           = if (A3A P cur N).any (fun r => (r.1.1[k]?).isSome) then
               Sum.inl (Sum.inr (Sum.inr (Sum.inl (none, cur.1[k]?))), A3tape δ q0 w P cur N k)
             else if (A3A P cur N).all (fun r => acc (A3Q δ q0 cur.1 r.1.1 r.2.2 k)) then
               Sum.inl (Sum.inr (Sum.inr (Sum.inr 0)), A3tape δ q0 w P cur N k)
             else Sum.inr false := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_U_row A3_U_rows
        have h : passRes (A3f δ q0 acc) (Sum.inr (Sum.inl (none, none, false, false, true))) (A3tape δ q0 w P cur N k)
           = (Sum.inr (Sum.inl (none, cur.1[k]?, true, (A3A P cur N).any (fun r => (r.1.1[k]?).isSome),
              (A3A P cur N).all (fun r => acc (A3Q δ q0 cur.1 r.1.1 r.2.2 k)))), A3tape δ q0 w P cur N k) := by
          unfold A3tape A3A
          refine A3_pass_comp _ (A3_pre δ q0 acc _ w) ?_
          simp only [List.flatMap_append, List.flatMap_cons, List.any_append, List.any_cons, List.all_append, List.all_cons]
          refine A3_pass_comp _ (A3_L_inert δ q0 acc cur.1 k none false true rfl _ (by simp) false true)
            (A3_pass_comp _ (A3_L_row δ q0 acc cur.1 k (cur, false, false) _ _ _ _) ?_)
          refine (A3_L_inert δ q0 acc cur.1 k _ true false rfl _ ?_ _ _).trans ?_
          · intro r hr
            simp only [A3ann, List.mem_append, List.mem_map] at hr
            rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
          · simp [Bool.or_assoc, Bool.and_assoc]
        rw [A3_sw _ _ h]
        simp only [A3g]
        split_ifs <;> rfl
      have A3_step_U {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) (k : ℕ) :
          swStep (A3f δ q0 acc) A3g (Sum.inl (Sum.inr (Sum.inr (Sum.inl (none, cur.1[k]?))), A3tape δ q0 w P cur N k))
           = Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)), A3tape δ q0 w P cur N (k+1)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_step_L
        have h : passRes (A3f δ q0 acc) (Sum.inr (Sum.inr (Sum.inl (none, cur.1[k]?)))) (A3tape δ q0 w P cur N k)
            = (Sum.inr (Sum.inr (Sum.inl (none, cur.1[k]?))), A3tape δ q0 w P cur N (k+1)) := by
          unfold A3tape
          exact A3_pass_comp _ (A3_pre δ q0 acc _ w) (A3_U_rows δ q0 acc cur.1 k _)
        rw [A3_sw _ _ h]
        first | done | rfl
      have A3_step_R_nil {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (P : List (List Col × T)) (cur : List Col × T) (k : ℕ) :
          swStep (A3f δ q0 acc) A3g (Sum.inl (Sum.inr (Sum.inr (Sum.inr 0)), A3tape δ q0 w P cur [] k))
           = Sum.inr true := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_fmt A3_row0 A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_step_L A3_step_U
        have h := A3_pass_comp _ (A3_pre δ q0 acc (Sum.inr (Sum.inr 0)) w) (A3_pass_comp _
          (A3_R_inert δ q0 acc 0 (by decide) cur.1 cur.1 k true (Or.inl rfl)
            (P.map (fun r => (r, true, false))) (by simp))
          (A3_R_row δ q0 acc 0 (A3row δ q0 cur.1 k (cur, false, false))))
        have h' := A3_sw _ A3g h
        simp only [A3row] at h'
        simpa [A3tape, A3A, A3ann, A3g, A3row] using h'
      have A3_step_R_cons {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (P : List (List Col × T)) (cur nx : List Col × T) (N : List (List Col × T)) (k : ℕ) :
          swStep (A3f δ q0 acc) A3g (Sum.inl (Sum.inr (Sum.inr (Sum.inr 0)), A3tape δ q0 w P cur (nx :: N) k))
           = Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)), A3tape δ q0 w (P ++ [cur]) nx N 0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_fmt A3_L_row A3_L_inert A3_U_row A3_U_rows A3_step_L A3_step_U A3_step_R_nil
        obtain ⟨c, hc, hc2⟩ := A3_R_tail δ q0 acc cur.1 nx.1 k (nx, false, true) (N.map (fun r => (r, false, false))) rfl (by simp)
        have h0 := A3_R_row δ q0 acc 0 (A3row δ q0 cur.1 k (cur, false, false))
        rw [A3_row0 (a' := nx.1)] at h0
        have hh : (A3row δ q0 cur.1 k (cur, false, false)).2.2.1 = false := rfl
        rw [hh] at h0
        simp only [Bool.false_eq_true, if_false, if_true] at h0
        have h := A3_pass_comp _ (A3_pre δ q0 acc (Sum.inr (Sum.inr 0)) w) (A3_pass_comp _
          (A3_R_inert δ q0 acc 0 (by decide) cur.1 nx.1 k true (Or.inl rfl)
            (P.map (fun r => (r, true, false))) (by simp))
          (A3_pass_comp _ h0 hc))
        have h' := A3_sw _ A3g h
        have e1 : A3tape δ q0 w P cur (nx :: N) k = (List.map (some ∘ Sum.inl) w ++ [none] ++
                    (List.flatMap (fun r => A3gr (A3row δ q0 cur.1 k r)) (List.map (fun r => (r, true, false)) P) ++
                      (A3gr (A3row δ q0 cur.1 k (cur, false, false)) ++
                        List.flatMap (fun r => A3gr (A3row δ q0 cur.1 k r))
                          ((nx, false, true) :: N.map (fun r => (r, false, false)))))) := by
          simp [A3tape, A3A, A3ann]
        rw [e1, h']
        have e2 : A3g (Sum.inr (Sum.inr (Sum.inr c)) : (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4)))) = Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true))) := by
          rcases hc2 with rfl | rfl <;> simp [A3g]
        rw [e2]
        simp [A3tape, A3A, List.map_map, Function.comp_def]
      have A3_step_R_init {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (rows : List (List Col × T)) :
          swStep (A3f δ q0 acc) A3g (Sum.inl (Sum.inr (Sum.inr (Sum.inr 1)),
            (w.map (some ∘ Sum.inl) ++ [none]) ++ rows.flatMap (fun r => A3gr (A3row δ q0 [] 0 (r, false, false)))))
           = match rows with
             | [] => Sum.inr true
             | cur :: N => Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)), A3tape δ q0 w [] cur N 0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_fmt A3_R_row A3_row0 A3_R_inert A3_L_row A3_L_inert A3_U_row A3_U_rows A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons
        match rows with
        | [] =>
          have h := A3_sw _ A3g (A3_pre (T := T) δ q0 acc (Sum.inr (Sum.inr 1)) w)
          simpa [A3g] using h
        | cur :: N =>
          obtain ⟨c, hc, hc2⟩ := A3_R_tail δ q0 acc [] cur.1 0 (cur, false, false) (N.map (fun r => (r, false, false))) rfl (by simp)
          have h := A3_pass_comp _ (A3_pre δ q0 acc (Sum.inr (Sum.inr 1)) w) hc
          have h' := A3_sw _ A3g h
          have e2 : A3g (Sum.inr (Sum.inr (Sum.inr c)) : (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4)))) = Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true))) := by
            rcases hc2 with rfl | rfl <;> simp [A3g]
          rw [e2] at h'
          have e1 : (cur :: N).flatMap (fun r => A3gr (A3row δ q0 [] 0 (r, false, false))) =
            ((cur, false, false) :: N.map (fun r => (r, false, false))).flatMap (fun r => A3gr (A3row δ q0 [] 0 r)) := by
            simp [List.flatMap_map]
          rw [e1, h']
          simp [A3tape, A3A, List.map_map, Function.comp_def]
      have A3_inner {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) (M : ℕ)
          (hM : ∀ k, k ≤ M → ((A3A P cur N).any (fun r => (r.1.1[k]?).isSome) = true ↔ k < M)) :
          ∀ j k, k + j = M →
          (swStep (A3f δ q0 acc) A3g)^[2 * j + 1] (Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)), A3tape δ q0 w P cur N k))
           = if (A3A P cur N).all (fun r => acc (A3Q δ q0 cur.1 r.1.1 r.2.2 M)) then
               Sum.inl (Sum.inr (Sum.inr (Sum.inr 0)), A3tape δ q0 w P cur N M)
             else Sum.inr false := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_R_nil A3_step_R_cons A3_step_R_init
        intro j
        induction j with
        | zero =>
          intro k hk
          obtain rfl : k = M := by omega
          have h1 : ¬ ((A3A P cur N).any (fun r => (r.1.1[k]?).isSome) = true) := by
            rw [hM k le_rfl]; omega
          simp only [Nat.mul_zero, Nat.zero_add, Function.iterate_one]
          rw [A3_step_L, if_neg h1]
        | succ j ih =>
          intro k hk
          have h1 : ((A3A P cur N).any (fun r => (r.1.1[k]?).isSome) = true) := by
            rw [hM k (by omega)]; omega
          have e : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by ring
          rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply, A3_step_L, if_pos h1, A3_step_U]
          exact ih (k+1) (by omega)
      have A3_inr {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (n : ℕ) (b : Bool) : (swStep (A3f (T := T) δ q0 acc) A3g)^[n] (Sum.inr b) = Sum.inr b := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply]; exact ih
      have A3_len {Col : Type} {T : Type} (k : ℕ) (L : List (List Col × T)) :
          L.any (fun r => (r.1[k]?).isSome) = true ↔ k < (L.map (fun r => r.1.length)).foldr max 0 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr
        induction L with
        | nil => simp
        | cons r L ih => 
          simp only [List.any_cons, Bool.or_eq_true, ih, List.map_cons, List.foldr_cons, lt_max_iff]
          simp
      have A3A_map {Col : Type} {T : Type} (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) :
          (A3A P cur N).map (·.1) = P ++ cur :: N := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len
        simp only [A3A, A3ann, List.map_append, List.map_cons, List.map_map, Function.comp_def, List.map_id']
        rw [List.take_append_drop]
      have A3A_get {Col : Type} {T : Type} (P : List (List Col × T)) (cur : List Col × T) (N : List (List Col × T)) (j : ℕ) :
          (A3A P cur N)[j]? = ((P ++ cur :: N)[j]?).map (fun r => (r, decide (j < P.length), decide (j = P.length + 1))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map
        unfold A3A
        by_cases hj : j < P.length
        · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_append_left hj]
          have : j ≠ P.length + 1 := by omega
          simp [hj, this]
        · obtain ⟨m, rfl⟩ : ∃ m, j = P.length + m := ⟨j - P.length, by omega⟩
          rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)]
          rcases m with _ | _ | m
          · simp
          · rcases N with _ | ⟨n, N⟩ <;> simp [A3ann]
          · rcases N with _ | ⟨n, N⟩ <;> simp [A3ann]
      have A3_outer {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (M : ℕ) : ∀ (N : List (List Col × T)) (P : List (List Col × T)) (cur : List Col × T)
          (_ : M = ((P ++ cur :: N).map (fun r => r.1.length)).foldr max 0),
          ∃ n, n ≤ (N.length + 1) * (2 * M + 2) ∧ ∃ b : Bool,
          (swStep (A3f δ q0 acc) A3g)^[n] (Sum.inl (Sum.inr (Sum.inl (none, none, false, false, true)), A3tape δ q0 w P cur N 0))
           = Sum.inr b ∧ (b = true ↔ ∀ (P' : List (List Col × T)) (c : List Col × T) (N' : List (List Col × T)),
              P ++ cur :: N = P' ++ c :: N' → P.length ≤ P'.length →
                (A3A P' c N').all (fun r => acc (A3Q δ q0 c.1 r.1.1 r.2.2 M)) = true) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_init A3_inr A3A_get
        intro N
        induction N with
        | nil =>
          intro P cur hMd
          have hM : ∀ k, k ≤ M → ((A3A P cur []).any (fun r => (r.1.1[k]?).isSome) = true ↔ k < M) := by
            intro k _
            rw [hMd, ← A3_len, ← A3A_map, List.any_map]; rfl
          have hin := A3_inner δ q0 acc w P cur [] M hM M 0 (by omega)
          refine ⟨1 + (2 * M + 1), by simp; omega, (A3A P cur []).all (fun r => acc (A3Q δ q0 cur.1 r.1.1 r.2.2 M)), ?_, ?_⟩
          · rw [Function.iterate_add_apply, hin, Function.iterate_one]
            split_ifs with h
            · rw [A3_step_R_nil, h]
            · rw [Bool.eq_false_iff.2 h]; first | done | rfl
          · constructor
            · intro h P' c N' he hl
              have hl2 := congrArg List.length he
              simp only [List.length_append, List.length_cons, List.length_nil] at hl2
              obtain ⟨rfl, h3⟩ := List.append_inj he (by omega)
              simp only [List.cons.injEq] at h3
              obtain ⟨rfl, rfl⟩ := h3
              exact h
            · intro h
              exact h P cur [] rfl le_rfl
        | cons nx N ih =>
          intro P cur hMd
          have hM : ∀ k, k ≤ M → ((A3A P cur (nx :: N)).any (fun r => (r.1.1[k]?).isSome) = true ↔ k < M) := by
            intro k _
            rw [hMd, ← A3_len, ← A3A_map, List.any_map]; rfl
          have hin := A3_inner δ q0 acc w P cur (nx :: N) M hM M 0 (by omega)
          by_cases hall : (A3A P cur (nx :: N)).all (fun r => acc (A3Q δ q0 cur.1 r.1.1 r.2.2 M)) = true
          · obtain ⟨n, hn, b, hb, hiff⟩ := ih (P ++ [cur]) nx (by simpa using hMd)
            refine ⟨n + (1 + (2 * M + 1)), ?_, b, ?_, ?_⟩
            · simp only [List.length_cons]; nlinarith
            · rw [Function.iterate_add_apply, Function.iterate_add_apply, hin, if_pos hall, Function.iterate_one,
                A3_step_R_cons, hb]
            · rw [hiff]
              constructor
              · intro h P' c N' he hl
                rcases Nat.lt_or_ge P.length P'.length with hlt | hge
                · exact h P' c N' (by simpa using he) (by simp; omega)
                · obtain ⟨rfl, h3⟩ := List.append_inj he (by omega)
                  simp only [List.cons.injEq] at h3
                  obtain ⟨rfl, rfl⟩ := h3
                  exact hall
              · intro h P' c N' he hl
                simp only [List.length_append, List.length_cons, List.length_nil] at hl
                exact h P' c N' (by simpa using he) (by omega)
          · refine ⟨2 * M + 1, ?_, false, ?_, ?_⟩
            · simp only [List.length_cons]; nlinarith
            · rw [hin, if_neg hall]
            · constructor
              · intro h; cases h
              · intro h
                exact absurd (h P cur (nx :: N) rfl le_rfl) hall
      have A3_sem {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (rows : List (List Col × T)) (M : ℕ) :
          (∀ (i j : ℕ) (hi : i < rows.length) (hj : j < rows.length),
              acc ((List.range M).foldl
                (fun q t => δ q (rows[i].1[t]?) (rows[j].1[t]?)) (q0 (decide (j = i + 1)))) = true) ↔
          ∀ (P' : List (List Col × T)) (c : List Col × T) (N' : List (List Col × T)),
              rows = P' ++ c :: N' → 
                (A3A P' c N').all (fun r => acc (A3Q δ q0 c.1 r.1.1 r.2.2 M)) = true := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3_outer
        constructor
        · rintro h P c N rfl
          rw [List.all_eq_true]
          intro r hr
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
          rw [A3A_get] at hj
          simp only [Option.map_eq_some_iff] at hj
          obtain ⟨x, hx, rfl⟩ := hj
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
          have := h P.length j (by simp) hj
          simpa [A3Q] using this
        · intro h i j hi hj
          have he : rows = rows.take i ++ rows[i] :: rows.drop (i+1) := by simp
          have h1 := h _ _ _ he
          rw [List.all_eq_true] at h1
          have h2 := A3A_get (rows.take i) rows[i] (rows.drop (i+1)) j
          rw [← he, List.getElem?_eq_getElem hj] at h2
          have h3 := h1 _ (List.mem_of_getElem? h2)
          have hl : (rows.take i).length = i := by simp; omega
          rw [hl] at h3
          exact h3
      have A3_iota_rows {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (rows : List (List Col × T)) :
          ((rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr)).map
            (A3iota (Col := Col) (T := T) (Q := Q) q0)
           = rows.flatMap (fun r => A3gr (A3row δ q0 [] 0 (r, false, false))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem
        induction rows with
        | nil => rfl
        | cons r rows ih =>
          simp only [List.flatMap_cons, List.map_append, ih]
          congr 1
          simp [A3gr, A3row, A3Q, A3iota, Function.comp_def]
      have A3_iota_pre {Col : Type} {T : Type} {Q : Type} (q0 : Bool → Q) (w : List BSym) :
          (w.map (some ∘ Sum.inl)).map (A3iota (Col := Col) (T := T) (Q := Q) q0) = w.map (some ∘ Sum.inl) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows
        simp [A3iota, Function.comp_def]
      have A3_fmt_rows {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (rows : List (List Col × T)) :
          (rows.flatMap (fun r => A3gr (A3row δ q0 [] 0 (r, false, false)))).foldl A3fmt 1 = 1 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre
        induction rows with
        | nil => rfl
        | cons r rows ih =>
          have hc : ∀ (l : List (Col × Bool)) (s : Fin 4), s = 1 ∨ s = 2 →
              ((l.map (fun y => some (Sum.inr (Sum.inl y)))).foldl (A3fmt (Col := Col) (T := T) (Q := Q)) s = 1 ∨
              (l.map (fun y => some (Sum.inr (Sum.inl y)))).foldl (A3fmt (Col := Col) (T := T) (Q := Q)) s = 2) := by
            intro l
            induction l with
            | nil => intro s hs; exact hs
            | cons y l ih =>
              intro s hs
              simp only [List.map_cons, List.foldl_cons]
              apply ih
              right
              simp [A3fmt, hs]
          rw [List.flatMap_cons, List.foldl_append]
          have : (A3gr (A3row δ q0 [] 0 (r, false, false))).foldl A3fmt 1 = 1 := by
            unfold A3gr
            rw [List.foldl_append]
            have := hc (A3row δ q0 [] 0 (r, false, false)).1 1 (Or.inl rfl)
            simp [A3fmt, this]
          rw [this, ih]
      have A3_fmt_pre {Col : Type} {T : Type} {Q : Type} (w : List BSym) :
          (w.map (some ∘ Sum.inl)).foldl (A3fmt (Col := Col) (T := T) (Q := Q)) 0 = 0 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows
        induction w with
        | nil => rfl
        | cons c w ih => simpa [A3fmt] using ih
      have A3_parse {Col : Type} {T : Type} {Q : Type} (q0 : Bool → Q) (u : List (Option (BSym ⊕ (Col ⊕ T)))) :
          ((u.map (A3iota (Q := Q) q0)).foldl A3fmt 0 = 0 → ∃ w : List BSym, u = w.map (some ∘ Sum.inl)) ∧
          ((u.map (A3iota (Q := Q) q0)).foldl A3fmt 0 = 1 → ∃ (w : List BSym) (rows : List (List Col × T)),
            u = w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr)) ∧
          ((u.map (A3iota (Q := Q) q0)).foldl A3fmt 0 = 2 → ∃ (w : List BSym) (rows : List (List Col × T)) (cs : List Col),
            u = w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r : List Col × T => r.1.map Sum.inl ++ [Sum.inr r.2]) ++ cs.map Sum.inl).map (some ∘ Sum.inr)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre
        induction u using List.reverseRecOn with
        | nil => exact ⟨fun _ => ⟨[], rfl⟩, by simp, by simp⟩
        | append_singleton u c ih =>
          simp only [List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
          generalize (u.map (A3iota (Q := Q) q0)).foldl A3fmt 0 = s at ih ⊢
          obtain ⟨h0, h1, h2⟩ := ih
          rcases c with _ | b | y | t
          · by_cases hs : s = 0
            · obtain ⟨w, rfl⟩ := h0 hs
              refine ⟨by simp [A3fmt, A3iota, hs], fun _ => ⟨w, [], by simp⟩, by simp [A3fmt, A3iota, hs]⟩
            · simp [A3fmt, A3iota, hs]
          · by_cases hs : s = 0
            · obtain ⟨w, rfl⟩ := h0 hs
              refine ⟨fun _ => ⟨w ++ [b], by simp⟩, by simp [A3fmt, A3iota, hs], by simp [A3fmt, A3iota, hs]⟩
            · simp [A3fmt, A3iota, hs]
          · by_cases hs : s = 1 ∨ s = 2
            · refine ⟨by simp [A3fmt, A3iota, hs], by simp [A3fmt, A3iota, hs], fun _ => ?_⟩
              rcases hs with hs | hs
              · obtain ⟨w, rows, rfl⟩ := h1 hs
                exact ⟨w, rows, [y], by simp⟩
              · obtain ⟨w, rows, cs, rfl⟩ := h2 hs
                exact ⟨w, rows, cs ++ [y], by simp⟩
            · simp [A3fmt, A3iota, hs]
          · by_cases hs : s = 1 ∨ s = 2
            · refine ⟨by simp [A3fmt, A3iota, hs], fun _ => ?_, by simp [A3fmt, A3iota, hs]⟩
              rcases hs with hs | hs
              · obtain ⟨w, rows, rfl⟩ := h1 hs
                exact ⟨w, rows ++ [([], t)], by simp⟩
              · obtain ⟨w, rows, cs, rfl⟩ := h2 hs
                exact ⟨w, rows ++ [(cs, t)], by simp⟩
            · simp [A3fmt, A3iota, hs]
      have A3_bound  (n m M : ℕ) (hm : m ≤ n) (hM : M ≤ n) : m * (2 * M + 2) + 2 ≤ n ^ 10 + 10 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse
        have h1 : m * (2 * M + 2) ≤ n * (2 * n + 2) := Nat.mul_le_mul hm (by omega)
        rcases n with _ | _ | n
        · omega
        · simp at h1 ⊢; omega
        · have h2 : 2 ^ 8 ≤ (n+2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
          have h3 : (n + 1 + 1) ^ 10 = (n+2)^8 * ((n+2)*(n+2)) := by ring
          rw [h3]
          nlinarith [Nat.mul_le_mul_right ((n+2)*(n+2)) h2]
      have A3_M_le {Col : Type} {T : Type} (rows : List (List Col × T)) :
          (rows.map (fun r => r.1.length)).foldr max 0 ≤ (rows.flatMap (fun r => r.1.map (Sum.inl : Col → Col ⊕ T) ++ [Sum.inr r.2])).length
          ∧ rows.length ≤ (rows.flatMap (fun r => r.1.map (Sum.inl : Col → Col ⊕ T) ++ [Sum.inr r.2])).length := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound
        induction rows with
        | nil => simp
        | cons r rows ih =>
          simp only [List.map_cons, List.foldr_cons, List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            List.length_nil]
          omega
      have A3_run {Col : Type} {T : Type} {Q : Type} (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) (w : List BSym) (rows : List (List Col × T)) (u : List (Option (BSym ⊕ (Col ⊕ T))))
          (hu : u = w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr)) :
          ∃ n, n ≤ u.length ^ 10 + 10 ∧ ∃ b : Bool,
            (swStep (A3f δ q0 acc) A3g)^[n] (Sum.inl (Sum.inl 0, u.map (A3iota q0))) = Sum.inr b ∧ 
            (b = true ↔ ∀ (i j : ℕ) (hi : i < rows.length) (hj : j < rows.length),
              acc ((List.range ((rows.map (fun r => r.1.length)).foldr max 0)).foldl
                (fun q t => δ q (rows[i].1[t]?) (rows[j].1[t]?)) (q0 (decide (j = i + 1)))) = true) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_inner A3_inr A3_len A3A_map A3A_get A3_parse
        have hm : u.map (A3iota q0) = (w.map (some ∘ Sum.inl) ++ [none]) ++
            rows.flatMap (fun r => A3gr (A3row δ q0 [] 0 (r, false, false))) := by
          rw [hu, List.map_append, List.map_cons, A3_iota_pre, A3_iota_rows δ q0]
          simp [A3iota]
        have hf : (u.map (A3iota q0)).foldl A3fmt 0 = 1 := by
          rw [hm, List.foldl_append, List.foldl_append, A3_fmt_pre]
          exact A3_fmt_rows δ q0 rows
        have hs1 : swStep (A3f δ q0 acc) A3g (Sum.inl (Sum.inl 0, u.map (A3iota q0)))
            = Sum.inl (Sum.inr (Sum.inr (Sum.inr 1)), u.map (A3iota q0)) := by
          rw [A3_sw _ _ (A3_fmt δ q0 acc _ 0), hf]
          simp [A3g]
        have hs2 := A3_step_R_init δ q0 acc w rows
        rw [← hm] at hs2
        rcases rows with _ | ⟨cur, N⟩
        · refine ⟨2, by omega, true, ?_, by simp⟩
          rw [Function.iterate_succ_apply, hs1, Function.iterate_one, hs2]
        · obtain ⟨n, hn, b, hb, hiff⟩ := A3_outer δ q0 acc w _ N [] cur rfl
          refine ⟨n + 2, ?_, b, ?_, ?_⟩
          · have h1 := A3_M_le (cur :: N)
            have h2 : ((cur :: N).flatMap (fun r => r.1.map (Sum.inl : Col → Col ⊕ T) ++ [Sum.inr r.2])).length ≤ u.length := by
              rw [hu]
              simp only [List.length_append, List.length_cons, List.length_map]
              omega
            refine le_trans ?_ (A3_bound u.length (cur :: N).length _ (h1.2.trans h2) (h1.1.trans h2))
            simpa using hn
          · rw [Function.iterate_succ_apply, hs1, Function.iterate_succ_apply, hs2]
            exact hb
          · rw [hiff, A3_sem]
            simp
      have SD_pairs {Col T Q : Type} [Fintype Col] [Fintype T] [Fintype Q]
          (δ : Q → Option Col → Option Col → Q) (q0 : Bool → Q) (acc : Q → Bool) :
          SD { s : List (Option (BSym ⊕ (Col ⊕ T))) | ∃ (w : List BSym) (rows : List (List Col × T)),
            s = w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr) ∧
            ∀ (i j : ℕ) (hi : i < rows.length) (hj : j < rows.length),
              acc ((List.range ((rows.map (fun r => r.1.length)).foldr max 0)).foldl
                (fun q t => δ q (rows[i].1[t]?) (rows[j].1[t]?)) (q0 (decide (j = i + 1)))) = true } := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_bound A3_M_le
        refine ⟨(Option (BSym ⊕ ((Col × Bool) ⊕ (T × Bool × Q)))), (Fin 4 ⊕ ((Option Col × Option Col × Bool × Bool × Bool) ⊕ ((Option Col × Option Col) ⊕ Fin 4))), inferInstance, inferInstance, A3iota q0, A3f δ q0 acc, A3g, Sum.inl 0, 10, fun u => ?_⟩
        by_cases h : ∃ (w : List BSym) (rows : List (List Col × T)), u = w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr)
        · obtain ⟨w, rows, hu⟩ := h
          obtain ⟨n, hn, b, hb, hiff⟩ := A3_run δ q0 acc w rows u hu
          refine ⟨n, hn, b, hb, fun h => ⟨w, rows, hu, hiff.1 h⟩, ?_⟩
          rintro ⟨w', rows', hu', hp⟩
          obtain ⟨n', -, b', hb', hiff'⟩ := A3_run δ q0 acc w' rows' u hu'
          have hbt := hiff'.2 hp
          rw [hbt] at hb'
          have e1 : (swStep (A3f δ q0 acc) A3g)^[n' + n] (Sum.inl (Sum.inl 0, u.map (A3iota q0))) = Sum.inr b := by
            rw [Function.iterate_add_apply, hb, A3_inr]
          have e2 : (swStep (A3f δ q0 acc) A3g)^[n + n'] (Sum.inl (Sum.inl 0, u.map (A3iota q0))) = Sum.inr true := by
            rw [Function.iterate_add_apply, hb', A3_inr]
          rw [add_comm, e1] at e2
          exact Sum.inr.inj e2
        · refine ⟨1, by omega, false, ?_, ?_⟩
          · have hne : (u.map (A3iota (Q := Q) q0)).foldl A3fmt 0 ≠ 1 := fun h' => h ((A3_parse q0 u).2.1 h')
            rw [Function.iterate_one, A3_sw _ _ (A3_fmt δ q0 acc _ 0)]
            simp [A3g, hne]
          · constructor
            · intro h; cases h
            · rintro ⟨w, rows, hu, -⟩
              exact absurd ⟨w, rows, hu⟩ h
      let colVal {F : ℕ} (r : List (Fin F → Bool)) (i : Fin F) : ℕ :=
        r.foldr (fun c v => (if c i then 1 else 0) + 2 * v) 0
      have colVal_tail {F : ℕ} (a : List (Fin F → Bool)) (i : Fin F) :
          (colVal a i : ℤ) = (a[0]?.elim 0 (fun c => if c i then 1 else 0) : ℤ) + 2 * (colVal a.tail i : ℤ) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs
        cases a with
        | nil => simp [colVal]
        | cons h t =>
          simp only [colVal, List.foldr_cons, List.tail_cons, List.getElem?_cons_zero, Option.elim_some]
          push_cast
          split_ifs <;> simp
      have bitsum_le {F : ℕ} (c : Fin F → ℤ) (o : Option (Fin F → Bool)) :
          |∑ i, c i * (o.elim 0 (fun d => if d i then 1 else 0) : ℤ)| ≤ ∑ i, |c i| := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        cases o with
        | none => simp
        | some d =>
          simp only [Option.elim_some]
          split_ifs <;> simp
      have foldl_range_tail {Q α : Type} (δ : Q → Option α → Option α → Q) (N : ℕ) (a b : List α) (q : Q) :
          (List.range (N+1)).foldl (fun q t => δ q (a[t]?) (b[t]?)) q
            = (List.range N).foldl (fun q t => δ q (a.tail[t]?) (b.tail[t]?)) (δ q (a[0]?) (b[0]?)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        simp only [List.getElem?_tail, Nat.succ_eq_add_one]
      have lin_dfa {F : ℕ} (R : (Fin F → ℕ) → (Fin F → ℕ) → Prop) (hR : Lin2 R) :
          ∃ (Q : Type) (_ : Fintype Q) (δ : Q → Option (Fin F → Bool) → Option (Fin F → Bool) → Q) (q0 : Q) (acc : Q → Bool),
            ∀ (a b : List (Fin F → Bool)) (N : ℕ), a.length ≤ N → b.length ≤ N →
              (acc ((List.range N).foldl (fun q t => δ q (a[t]?) (b[t]?)) q0) = true ↔ R (colVal a) (colVal b)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs
        classical
        obtain ⟨q, c, b0, Φ, hΦ⟩ := hR
        let K : ℤ := ∑ l, (|b0 l| + ((∑ i, |c l 0 i|) + ∑ i, |c l 1 i|))
        have hterm : ∀ l, 0 ≤ |b0 l| + ((∑ i, |c l 0 i|) + ∑ i, |c l 1 i|) := fun l => by positivity
        have hle : ∀ l, |b0 l| + ((∑ i, |c l 0 i|) + ∑ i, |c l 1 i|) ≤ K := fun l =>
          Finset.single_le_sum (f := fun l => |b0 l| + ((∑ i, |c l 0 i|) + ∑ i, |c l 1 i|))
            (fun l _ => hterm l) (Finset.mem_univ l)
        have hK0 : 0 ≤ K := Finset.sum_nonneg fun l _ => hterm l
        have hK : -K ≤ K := by omega
        let B : Fin q → Option (Fin F → Bool) → Option (Fin F → Bool) → ℤ := fun l oa ob =>
          (∑ i, c l 0 i * (oa.elim 0 (fun d => if d i then 1 else 0) : ℤ)) +
          (∑ i, c l 1 i * (ob.elim 0 (fun d => if d i then 1 else 0) : ℤ))
        have hB : ∀ l oa ob, -K ≤ B l oa ob ∧ B l oa ob ≤ K := by
          intro l oa ob
          have h1 := abs_le.1 (bitsum_le (c l 0) oa)
          have h2 := abs_le.1 (bitsum_le (c l 1) ob)
          have h3 := hle l
          have h4 := abs_nonneg (b0 l)
          constructor <;> simp only [B] <;> linarith [h1.1, h1.2, h2.1, h2.2]
        let δ : (Fin q → Set.Icc (-K) K) → Option (Fin F → Bool) → Option (Fin F → Bool) → (Fin q → Set.Icc (-K) K) :=
          fun s oa ob l => Set.projIcc (-K) K hK (((s l : ℤ) - B l oa ob) / 2)
        have hδ : ∀ s oa ob l, ((δ s oa ob l : Set.Icc (-K) K) : ℤ) = ((s l : ℤ) - B l oa ob) / 2 := by
          intro s oa ob l
          have h1 := hB l oa ob
          have h2 := (s l).2.1
          have h3 := (s l).2.2
          simp only [δ, Set.coe_projIcc]
          rw [min_eq_right (by omega), max_eq_right (by omega)]
        let S : Fin q → List (Fin F → Bool) → List (Fin F → Bool) → ℤ := fun l a b =>
          (∑ i, c l 0 i * (colVal a i : ℤ)) + (∑ i, c l 1 i * (colVal b i : ℤ))
        have hS : ∀ l a b, S l a b = B l (a[0]?) (b[0]?) + 2 * S l a.tail b.tail := by
          intro l a b
          have e1 : ∀ i, c l 0 i * (colVal a i : ℤ) = c l 0 i * (a[0]?.elim 0 (fun d => if d i then 1 else 0) : ℤ)
              + 2 * (c l 0 i * (colVal a.tail i : ℤ)) := fun i => by rw [colVal_tail a i]; ring
          have e2 : ∀ i, c l 1 i * (colVal b i : ℤ) = c l 1 i * (b[0]?.elim 0 (fun d => if d i then 1 else 0) : ℤ)
              + 2 * (c l 1 i * (colVal b.tail i : ℤ)) := fun i => by rw [colVal_tail b i]; ring
          simp only [S, B]
          rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun i _ => e2 i),
            Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        have key : ∀ (N : ℕ) (a b : List (Fin F → Bool)) (s : Fin q → Set.Icc (-K) K), a.length ≤ N → b.length ≤ N →
            ∀ l, (0 ≤ (((List.range N).foldl (fun q t => δ q (a[t]?) (b[t]?)) s l : Set.Icc (-K) K) : ℤ)
              ↔ S l a b ≤ (s l : ℤ)) := by
          intro N
          induction N with
          | zero =>
            intro a b s ha hb l
            have ha' : a = [] := List.length_eq_zero_iff.1 (by omega)
            have hb' : b = [] := List.length_eq_zero_iff.1 (by omega)
            subst ha' hb'
            simp [S, colVal]
          | succ N ih =>
            intro a b s ha hb l
            rw [foldl_range_tail, ih a.tail b.tail _ (by simp; omega) (by simp; omega) l, hδ, hS l a b]
            omega
        have hb0 : ∀ l, b0 l ∈ Set.Icc (-K) K := by
          intro l
          have h1 := hle l
          have h2 : 0 ≤ (∑ i, |c l 0 i|) + ∑ i, |c l 1 i| := by positivity
          exact abs_le.1 (by linarith)
        refine ⟨Fin q → Set.Icc (-K) K, inferInstance, δ,
          fun l => ⟨b0 l, hb0 l⟩, fun s => decide (Φ (fun l => 0 ≤ (s l : ℤ))), ?_⟩
        intro a b N ha hb
        have h := funext fun l => propext (key N a b (fun l => ⟨b0 l, hb0 l⟩) ha hb l)
        rw [hΦ, decide_eq_true_iff, h]
      have Lin2_comb {F : ℕ} {R R' : (Fin F → ℕ) → (Fin F → ℕ) → Prop} (op : Prop → Prop → Prop)
          (h : Lin2 R) (h' : Lin2 R') : Lin2 (fun x y => op (R x y) (R' x y)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa
        obtain ⟨q, c, b, Φ, hΦ⟩ := h
        obtain ⟨q', c', b', Φ', hΦ'⟩ := h'
        refine ⟨q + q', Fin.append c c', Fin.append b b',
          fun p => op (Φ (fun l => p (Fin.castAdd q' l))) (Φ' (fun l => p (Fin.natAdd q l))), fun x y => ?_⟩
        simp only [Fin.append_left, Fin.append_right]
        rw [hΦ x y, hΦ' x y]
      have Lin2_not {F : ℕ} {R : (Fin F → ℕ) → (Fin F → ℕ) → Prop} (h : Lin2 R) : Lin2 (fun x y => ¬ R x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb
        obtain ⟨q, c, b, Φ, hΦ⟩ := h
        exact ⟨q, c, b, fun p => ¬ Φ p, fun x y => not_congr (hΦ x y)⟩
      have Lin2_and {F : ℕ} {R R' : (Fin F → ℕ) → (Fin F → ℕ) → Prop} (h : Lin2 R) (h' : Lin2 R') :
          Lin2 (fun x y => R x y ∧ R' x y) := Lin2_comb And h h'
      have Lin2_or {F : ℕ} {R R' : (Fin F → ℕ) → (Fin F → ℕ) → Prop} (h : Lin2 R) (h' : Lin2 R') :
          Lin2 (fun x y => R x y ∨ R' x y) := Lin2_comb Or h h'
      have Lin2_imp {F : ℕ} {R R' : (Fin F → ℕ) → (Fin F → ℕ) → Prop} (h : Lin2 R) (h' : Lin2 R') :
          Lin2 (fun x y => R x y → R' x y) := Lin2_comb (fun p q => p → q) h h'
      have Lin2_const {F : ℕ} (p : Prop) : Lin2 (fun (_ _ : Fin F → ℕ) => p) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp
        exact ⟨0, fun _ _ _ => 0, fun _ => 0, fun _ => p, fun _ _ => Iff.rfl⟩
      have Lin2_le {F : ℕ} {φ ψ : (Fin F → ℕ) → (Fin F → ℕ) → ℤ} (h : LinF φ) (h' : LinF ψ) :
          Lin2 (fun x y => φ x y ≤ ψ x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const
        obtain ⟨c, b, hc⟩ := h
        obtain ⟨c', b', hc'⟩ := h'
        refine ⟨1, fun _ e i => c e i - c' e i, fun _ => b' - b, fun p => p 0, fun x y => ?_⟩
        simp only [hc x y, hc' x y, sub_mul, Finset.sum_sub_distrib]
        constructor <;> intro h <;> linarith
      have Lin2_eq {F : ℕ} {φ ψ : (Fin F → ℕ) → (Fin F → ℕ) → ℤ} (h : LinF φ) (h' : LinF ψ) :
          Lin2 (fun x y => φ x y = ψ x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_or Lin2_imp Lin2_const
        have := Lin2_and (Lin2_le h h') (Lin2_le h' h)
        simpa only [le_antisymm_iff] using this
      have LinF_fst {F : ℕ} (i : Fin F) : LinF (fun (x _ : Fin F → ℕ) => (x i : ℤ)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq
        refine ⟨fun e j => if e = 0 ∧ j = i then 1 else 0, 0, fun x y => ?_⟩
        simp
      have LinF_snd {F : ℕ} (i : Fin F) : LinF (fun (_ y : Fin F → ℕ) => (y i : ℤ)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst
        refine ⟨fun e j => if e = 1 ∧ j = i then 1 else 0, 0, fun x y => ?_⟩
        simp
      have LinF_const {F : ℕ} (b : ℤ) : LinF (fun (_ _ : Fin F → ℕ) => b) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd
        exact ⟨fun _ _ => 0, b, fun x y => by simp⟩
      have LinF_add {F : ℕ} {φ ψ : (Fin F → ℕ) → (Fin F → ℕ) → ℤ} (h : LinF φ) (h' : LinF ψ) :
          LinF (fun x y => φ x y + ψ x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const
        obtain ⟨c, b, hc⟩ := h
        obtain ⟨c', b', hc'⟩ := h'
        refine ⟨fun e i => c e i + c' e i, b + b', fun x y => ?_⟩
        simp only [hc x y, hc' x y, add_mul, Finset.sum_add_distrib]
        ring
      have compress_chain {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ)
          (h2 : ∀ (j : Fin n) (r r' : Fin (Q.ops j).length), r'.val = r.val + 1 →
            S ⟨j, r⟩ + Q.proc ⟨j, r⟩ ≤ S ⟨j, r'⟩) (j : Fin n) :
          beginning Q S j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩ ≤ Q.completion S j := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add
        by_cases h : 0 < (Q.ops j).length
        · let g : ℕ → ℕ := fun i => if h : i < (Q.ops j).length then Q.proc ⟨j, ⟨i, h⟩⟩ else 0
          have hg : ∀ (i : ℕ) (hi : i < (Q.ops j).length), g i = Q.proc ⟨j, ⟨i, hi⟩⟩ := by
            intro i hi; simp only [g, dif_pos hi]
          have hsum : ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩
              = ∑ i ∈ Finset.range (Q.ops j).length, g i := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl (fun r _ => (hg r.1 r.2).symm)
          have hb : beginning Q S j = S ⟨j, ⟨0, h⟩⟩ := by
            unfold beginning; rw [dif_pos h]
          have key : ∀ (i : ℕ) (hi : i < (Q.ops j).length),
              S ⟨j, ⟨0, h⟩⟩ + ∑ x ∈ Finset.range i, g x ≤ S ⟨j, ⟨i, hi⟩⟩ := by
            intro i
            induction i with
            | zero => intro hi; simp
            | succ i ih =>
              intro hi
              have a1 := ih (by omega)
              have a2 := h2 j ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl
              rw [Finset.sum_range_succ, hg i (by omega)]
              omega
          have hl : (Q.ops j).length - 1 < (Q.ops j).length := by omega
          have k1 := key _ hl
          have k2 : S ⟨j, ⟨(Q.ops j).length - 1, hl⟩⟩ + Q.proc ⟨j, ⟨(Q.ops j).length - 1, hl⟩⟩
              ≤ Q.completion S j :=
            Finset.le_sup (f := fun r : Fin (Q.ops j).length => S ⟨j, r⟩ + Q.proc ⟨j, r⟩)
              (Finset.mem_univ _)
          have k3 : ∑ i ∈ Finset.range (Q.ops j).length, g i
              = ∑ i ∈ Finset.range ((Q.ops j).length - 1), g i + g ((Q.ops j).length - 1) := by
            rw [← Finset.sum_range_succ]
            congr 2
            omega
          rw [hsum, k3, hb, hg _ hl]
          omega
        · have hb : beginning Q S j = 0 := by
            unfold beginning; rw [dif_neg h]
          have h0 : (Q.ops j).length = 0 := by omega
          have : IsEmpty (Fin (Q.ops j).length) := by rw [h0]; infer_instance
          rw [hb, Finset.univ_eq_empty, Finset.sum_empty]
          omega
      have compress_step {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ)
          (hf : Q.IsFeasible S) (o0 : Q.Op) (ho : ∑ j, Q.release j + ∑ o, Q.proc o < S o0) :
          ∃ S' : Q.Op → ℕ, ∑ o, S' o < ∑ o, S o ∧ Q.IsFeasible S' ∧
            (CommonOrder Q S → CommonOrder Q S') ∧
            (∀ j, Q.completion S j = beginning Q S j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩ →
              Q.completion S' j = beginning Q S' j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩) ∧
            (∀ j, Q.completion S' j ≤ Q.completion S j) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add
        have hcard : (Finset.univ.biUnion (fun o : Q.Op => Finset.Ico (S o) (S o + Q.proc o))).card
            < (Finset.Ico (∑ j, Q.release j) (S o0)).card := by
          refine lt_of_le_of_lt Finset.card_biUnion_le ?_
          simp only [Nat.card_Ico, Nat.add_sub_cancel_left]
          omega
        obtain ⟨t, ht1, ht2⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        have hR : ∑ j, Q.release j ≤ t := (Finset.mem_Ico.1 ht1).1
        have ht0 : t < S o0 := (Finset.mem_Ico.1 ht1).2
        have hidle : ∀ o : Q.Op, ¬ (S o ≤ t ∧ t < S o + Q.proc o) := by
          intro o hh
          exact ht2 (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, Finset.mem_Ico.2 hh⟩)
        have hrel : ∀ j, Q.release j ≤ t := fun j =>
          le_trans (Finset.single_le_sum (f := fun j => Q.release j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)) hR
        obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ, ∀ s, φ s = if t < s then s - 1 else s := ⟨_, fun _ => rfl⟩
        have hmono : Monotone φ := by
          intro a b hab
          rw [hφ, hφ]; split_ifs <;> omega
        have hle : ∀ s, φ s ≤ s := by
          intro s; rw [hφ]; split_ifs <;> omega
        have hz : φ 0 = 0 := by rw [hφ]; split_ifs <;> omega
        have hadd : ∀ o : Q.Op, φ (S o) + Q.proc o = φ (S o + Q.proc o) := by
          intro o
          have := hidle o
          rw [hφ, hφ]; split_ifs <;> omega
        have hcomp : ∀ j, Q.completion (fun o => φ (S o)) j = φ (Q.completion S j) := by
          intro j
          unfold SchedComplexity.Shops.ShopInstance.completion
          rw [Finset.apply_sup_eq_sup_comp_of_linearOrder φ hmono hz]
          exact Finset.sup_congr rfl (fun r _ => hadd ⟨j, r⟩)
        have hbeg : ∀ j, beginning Q (fun o => φ (S o)) j = φ (beginning Q S j) := by
          intro j
          unfold beginning
          split_ifs
          · rfl
          · exact hz.symm
        obtain ⟨f1, f2, f3, f4⟩ := hf
        have g2 : ∀ (j : Fin n) (r r' : Fin (Q.ops j).length), r'.val = r.val + 1 →
            (fun o => φ (S o)) ⟨j, r⟩ + Q.proc ⟨j, r⟩ ≤ (fun o => φ (S o)) ⟨j, r'⟩ := by
          intro j r r' hr
          have := hmono (f2 j r r' hr)
          have h' := hadd ⟨j, r⟩
          show φ (S ⟨j, r⟩) + _ ≤ φ (S ⟨j, r'⟩)
          omega
        refine ⟨fun o => φ (S o), ?_, ⟨?_, g2, ?_, ?_⟩, ?_, ?_, ?_⟩
        · refine Finset.sum_lt_sum (fun o _ => hle _) ⟨o0, Finset.mem_univ _, ?_⟩
          rw [hφ, if_pos ht0]; omega
        · intro o
          have a1 := f1 o
          have a2 := hrel o.1
          show _ ≤ φ (S o)
          rw [hφ]; split_ifs <;> omega
        · intro o o' hne hm
          show φ (S o) + _ ≤ φ (S o') ∨ φ (S o') + _ ≤ φ (S o)
          rw [hadd, hadd]
          exact (f3 o o' hne hm).imp (fun h => hmono h) (fun h => hmono h)
        · intro j k hjk r'
          rw [hcomp]
          exact hmono (f4 j k hjk r')
        · rintro ⟨π, hπ⟩
          refine ⟨π, fun a b o o' hab h1 h2 h3 => ?_⟩
          show φ (S o) + _ ≤ φ (S o')
          rw [hadd]
          exact hmono (hπ a b o o' hab h1 h2 h3)
        · intro j hj
          have c := compress_chain Q (fun o => φ (S o)) g2 j
          rw [hcomp, hbeg] at c ⊢
          rw [hφ, hφ] at c ⊢
          split_ifs at c ⊢ <;> omega
        · intro j
          rw [hcomp]; exact hle _
      have compress_gen {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ)
          (hf : Q.IsFeasible S) :
          ∃ S' : Q.Op → ℕ, Q.IsFeasible S' ∧
            (CommonOrder Q S → CommonOrder Q S') ∧
            (∀ j, Q.completion S j = beginning Q S j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩ →
              Q.completion S' j = beginning Q S' j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩) ∧
            (∀ j, Q.completion S' j ≤ Q.completion S j) ∧
            ∀ o, S' o ≤ ∑ j, Q.release j + ∑ o, Q.proc o := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain
        have main : ∀ (N : ℕ) (S : Q.Op → ℕ), ∑ o, S o ≤ N → Q.IsFeasible S →
            ∃ S' : Q.Op → ℕ, Q.IsFeasible S' ∧
              (CommonOrder Q S → CommonOrder Q S') ∧
              (∀ j, Q.completion S j = beginning Q S j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩ →
                Q.completion S' j = beginning Q S' j + ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩) ∧
              (∀ j, Q.completion S' j ≤ Q.completion S j) ∧
              ∀ o, S' o ≤ ∑ j, Q.release j + ∑ o, Q.proc o := by
          intro N
          induction N with
          | zero =>
            intro S hN hf
            refine ⟨S, hf, id, fun _ h => h, fun _ => le_rfl, fun o => ?_⟩
            have := Finset.single_le_sum (f := S) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
            omega
          | succ N ih =>
            intro S hN hf
            by_cases hb : ∀ o, S o ≤ ∑ j, Q.release j + ∑ o, Q.proc o
            · exact ⟨S, hf, id, fun _ h => h, fun _ => le_rfl, hb⟩
            · push Not at hb
              obtain ⟨o0, ho⟩ := hb
              obtain ⟨S1, s1, s2, s3, s4, s5⟩ := compress_step Q S hf o0 ho
              obtain ⟨S2, t2, t3, t4, t5, t6⟩ := ih S1 (by omega) s2
              exact ⟨S2, t2, fun h => t3 (s3 h), fun j h => t4 j (s4 j h),
                fun j => le_trans (t5 j) (s5 j), t6⟩
        exact main _ S le_rfl hf
      have compress {n m : ℕ} (ell : ShopKind) (lam : Parameters) (k : Criterion) (I : Instance n m) (y : Bound k)
          (h : Meets ell lam k I y) :
          ∃ (a : Fin n → Fin m) (S : (realize ell I a).Op → ℕ),
            (let Q := realize ell I a
             Q.IsFeasible S ∧
             (ell = .permutation → CommonOrder Q S) ∧
             (Feature.noWait ∈ lam → ∀ j, Q.completion S j = beginning Q S j +
               ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩) ∧
             (Feature.deadlines ∈ lam → ∀ j, Q.completion S j ≤ I.due j) ∧
             ValueLE I Q S k y) ∧
            ∀ o, S o ≤ ∑ j, I.shop.release j + ∑ j, ((I.shop.ops j).map Prod.snd).sum := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step
        obtain ⟨a, S, hf, hp, hw, hd, hv⟩ := h
        obtain ⟨S', f', p', w', c', b'⟩ := compress_gen (realize ell I a) S hf
        refine ⟨a, S', ⟨f', fun h => p' (hp h), fun h j => w' j (hw h j),
          fun h j => le_trans (c' j) (hd h j), ?_⟩, fun o => ?_⟩
        · have hlat : ∀ j, lateness I (realize ell I a) S' j ≤ lateness I (realize ell I a) S j := by
            intro j
            have := c' j
            unfold lateness
            omega
          cases k with
          | cmax => exact fun j => le_trans (c' j) (hv j)
          | sumWC =>
            refine le_trans (Finset.sum_le_sum fun j _ => ?_) hv
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast c' j) (by positivity)
          | lmax => exact fun j => le_trans (hlat j) (hv j)
          | sumWT =>
            refine le_trans (Finset.sum_le_sum fun j _ => ?_) hv
            exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (hlat j)) (by positivity)
          | sumWU =>
            refine le_trans (Finset.sum_le_sum fun j _ => ?_) hv
            refine Nat.mul_le_mul_left _ ?_
            have := c' j
            unfold lateIndicator
            split_ifs <;> omega
        · refine le_trans (b' o) (le_of_eq ?_)
          have hr : ∀ j, (realize ell I a).release j = I.shop.release j := by
            intro j; unfold realize; split_ifs <;> rfl
          have ho : ∀ j, ((realize ell I a).ops j).map Prod.snd = (I.shop.ops j).map Prod.snd := by
            intro j; unfold realize; split_ifs
            · simp [List.map_map, Function.comp_def]
            · rfl
          have hs : ∀ (Q : SchedComplexity.Shops.ShopInstance n m),
              ∑ o, Q.proc o = ∑ j, ((Q.ops j).map Prod.snd).sum := by
            intro Q
            rw [Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Fin.sum_univ_getElem, ← (finCongr (List.length_map (as := Q.ops j) Prod.snd)).sum_comp]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [SchedComplexity.Shops.ShopInstance.proc]
          rw [hs, Finset.sum_congr rfl (fun j _ => hr j),
            Finset.sum_congr rfl (fun j _ => congrArg List.sum (ho j))]
      have SD_rows {Col T Q M : Type} [Fintype Col] [Fintype T] [Fintype Q] [Fintype M]
          (δ : Q → Col → Q) (q0 : Q) (acc : Q → T → Bool) (g : M → Bool → M) (m0 : M) (fin : M → Bool) :
          ∃ L : Lang (Option (BSym ⊕ (Col ⊕ T))), SD L ∧ ∀ (w : List BSym) (rows : List (List Col × T)),
            (w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr)) ∈ L ↔
            fin (rows.foldl (fun m r => g m (acc (r.1.foldl δ q0) r.2)) m0) = true := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress
        classical
        let step : Q × M → Option (BSym ⊕ (Col ⊕ T)) → Q × M := fun s l =>
          match l with
          | none => s
          | some (Sum.inl _) => s
          | some (Sum.inr (Sum.inl c)) => (δ s.1 c, s.2)
          | some (Sum.inr (Sum.inr t)) => (q0, g s.2 (acc s.1 t))
        refine ⟨_, SD_regular step (q0, m0) (fun s => fin s.2), ?_⟩
        intro w rows
        have h1 : ∀ (w : List BSym) (s : Q × M), (w.map (fun b => (some (Sum.inl b) : Option (BSym ⊕ (Col ⊕ T))))).foldl step s = s := by
          intro w
          induction w with
          | nil => intro s; rfl
          | cons a w ih => intro s; simp only [List.map_cons, List.foldl_cons]; exact ih s
        have h2 : ∀ (c : List Col) (s : Q × M), (c.map (fun b => (some (Sum.inr (Sum.inl b)) : Option (BSym ⊕ (Col ⊕ T))))).foldl step s = (c.foldl δ s.1, s.2) := by
          intro w
          induction w with
          | nil => intro s; rfl
          | cons a w ih => intro s; simp only [List.map_cons, List.foldl_cons]; rw [ih]
        have h3 : ∀ (rows : List (List Col × T)) (m : M),
            ((rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (fun b => (some (Sum.inr b) : Option (BSym ⊕ (Col ⊕ T))))).foldl step (q0, m)
             = (q0, rows.foldl (fun m r => g m (acc (r.1.foldl δ q0) r.2)) m) := by
          intro rows
          induction rows with
          | nil => intro m; rfl
          | cons r rows ih =>
            intro m
            have h2' := h2 r.1 (q0, m)
            simp only [List.flatMap_cons, List.map_append, List.foldl_append, List.map_map, Function.comp_def, List.foldl_cons, List.map_cons, List.map_nil, List.foldl_nil] at *
            rw [h2']
            exact ih _
        show fin ((List.foldl step (q0, m0) _).2) = true ↔ _
        have e1 := h1 w (q0, m0)
        have e3 := h3 rows m0
        rw [List.foldl_append, List.foldl_cons]
        simp only [Function.comp_def] at *
        rw [e1]
        change fin ((List.foldl step (q0, m0) _).2) = true ↔ _
        rw [e3]
      have SD_len {Y : Type} [Fintype Y] :
          ∃ L : Lang (Option (BSym ⊕ Y)), SD L ∧ ∀ (w : List BSym) (y : List Y),
            (w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)) ∈ L ↔ 2 ≤ w.length := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows
        classical
        let step : Bool × Bool → Option (BSym ⊕ Y) → Bool × Bool := fun s l =>
          match l with
          | some (Sum.inl _) => (true, s.1)
          | _ => s
        refine ⟨_, SD_regular step (false, false) (fun s => s.2), ?_⟩
        intro w y
        have h1 : ∀ (y : List Y) (s : Bool × Bool), (y.map (fun b => (some (Sum.inr b) : Option (BSym ⊕ Y)))).foldl step s = s := by
          intro w
          induction w with
          | nil => intro s; rfl
          | cons a w ih => intro s; simp only [List.map_cons, List.foldl_cons]; exact ih s
        have h2 : ∀ (w : List BSym), (w.map (fun b => (some (Sum.inl b) : Option (BSym ⊕ Y)))).foldl step (true, true) = (true, true) := by
          intro w
          induction w with
          | nil => rfl
          | cons a w ih => simp only [List.map_cons, List.foldl_cons]; exact ih
        show (List.foldl step (false, false) _).2 = true ↔ _
        rw [List.foldl_append, List.foldl_cons]
        simp only [Function.comp_def] at *
        rw [h1]
        change (List.foldl step (false, false) _).2 = true ↔ _
        match w with
        | [] => simp
        | [a] => simp [step]
        | a :: b :: w =>
          simp only [List.map_cons, List.foldl_cons]
          change (List.foldl step (true, true) _).2 = true ↔ _
          rw [h2]; simp
      have SD_emit {Y : Type} [Fintype Y] (em : Y → Option BSym) :
          ∃ L : Lang (Option (BSym ⊕ Y)), SD L ∧ ∀ (w : List BSym) (y : List Y),
            (w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)) ∈ L ↔ w = y.filterMap em := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len
        classical
        let h1 : Option (BSym ⊕ Y) → Option BSym := fun l => l.bind (Sum.elim some (fun _ => none))
        let h2 : Option (BSym ⊕ Y) → Option BSym := fun l => l.bind (Sum.elim (fun _ => none) em)
        refine ⟨_, SD_match h1 h2, ?_⟩
        intro w y
        show List.filterMap h1 _ = List.filterMap h2 _ ↔ _
        simp [List.filterMap_append, List.filterMap_map, List.filterMap_cons, Function.comp_def, h1, h2]
      have rend_w {Y : Type} (w w' : List BSym) (y y' : List Y)
          (h : (w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr) : List (Option (BSym ⊕ Y))) =
            w'.map (some ∘ Sum.inl) ++ none :: y'.map (some ∘ Sum.inr)) : w = w' := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit
        have := congrArg (List.filterMap (fun l : Option (BSym ⊕ Y) => l.bind (Sum.elim some (fun _ => none)))) h
        simpa [List.filterMap_append, List.filterMap_map, List.filterMap_cons, Function.comp_def] using this
      have run_one {Γ Q : Type} (δ : Q → Option Γ → Option Γ → Q) (q0 : Q) (a : List Γ) :
          (List.range a.length).foldl (fun q t => δ q (a[t]?) (([] : List Γ)[t]?)) q0 =
            a.foldl (fun q c => δ q (some c) none) q0 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w
        induction a using List.reverseRecOn with
        | nil => rfl
        | append_singleton l x ih =>
          rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append, List.foldl_append, ← ih]
          simp only [List.foldl_cons, List.foldl_nil]
          have : (List.range l.length).foldl (fun q t => δ q ((l ++ [x])[t]?) (([] : List Γ)[t]?)) q0 =
              (List.range l.length).foldl (fun q t => δ q (l[t]?) (([] : List Γ)[t]?)) q0 := by
            apply List.foldl_ext
            intro q t ht
            rw [List.getElem?_append_left (List.mem_range.mp ht)]
          rw [this]; simp
      have lin_one {F : ℕ} (A : (Fin F → ℕ) → Prop) (hA : Lin2 (fun x _ => A x)) :
          ∃ (Q : Type) (_ : Fintype Q) (δ : Q → ((Fin F → Bool) × Bool) → Q) (q0 : Q) (acc : Q → Bool),
            ∀ (a : List ((Fin F → Bool) × Bool)), acc (a.foldl δ q0) = true ↔ A (colVal (a.map Prod.fst)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w
        obtain ⟨Q, hQ, δ, q0, acc, h⟩ := lin_dfa _ hA
        refine ⟨Q, hQ, fun q c => δ q (some c.1) none, q0, acc, ?_⟩
        intro a
        have := h (a.map Prod.fst) [] (a.map Prod.fst).length le_rfl (Nat.zero_le _)
        rw [run_one, List.foldl_map] at this
        exact this
      have lin_flag {F : ℕ} (flag : Fin F) : Lin2 (fun (x : Fin F → ℕ) (_ : Fin F → ℕ) => x flag = 1) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one
        classical
        refine ⟨2, fun l s i => if s = 0 ∧ i = flag then (if l = 0 then 1 else -1) else 0,
          fun l => if l = 0 then 1 else -1, fun P => P 0 ∧ P 1, ?_⟩
        intro x y
        simp
        omega
      have out_dfa {F : ℕ} (num : Fin F) :
          ∃ (Q : Type) (_ : Fintype Q) (δ : Q → ((Fin F → Bool) × Bool) → Q) (q0 : Q) (acc : Q → Bool → Bool),
            (∀ a : List ((Fin F → Bool) × Bool), acc (a.foldl δ q0) true = true →
              a.filterMap (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) =
                (Nat.bits (colVal (a.map Prod.fst) num)).map (fun b => if b then BSym.one else BSym.zero)) ∧
            (∀ a : List ((Fin F → Bool) × Bool), acc (a.foldl δ q0) false = true →
              a.filterMap (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) = []) ∧
            (∀ (r : Fin F → ℕ) (B : ℕ), r num < 2 ^ B →
              acc (((List.range B).map (fun t => ((fun i => (r i).testBit t), decide (t < Nat.size (r num))))).foldl δ q0) true = true) ∧
            (∀ (r : Fin F → ℕ) (B : ℕ),
              acc (((List.range B).map (fun t => ((fun i => (r i).testBit t), false))).foldl δ q0) false = true) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag
        classical
        let δ : (Bool × Bool × Bool × Bool × Bool) → ((Fin F → Bool) × Bool) → (Bool × Bool × Bool × Bool × Bool) :=
          fun s c => (s.1 || c.2, s.2.1 || !c.2, (if c.2 then c.1 num else s.2.2.1),
            (s.2.2.2.1 && (!c.2 || !s.2.1)), (s.2.2.2.2 || (!c.2 && c.1 num)))
        have mono : ∀ (a : List ((Fin F → Bool) × Bool)) (s),
            (s.1 = true → (a.foldl δ s).1 = true) ∧
            (s.2.2.2.1 = false → (a.foldl δ s).2.2.2.1 = false) ∧
            (s.2.2.2.2 = true → (a.foldl δ s).2.2.2.2 = true) := by
          intro a
          induction a with
          | nil => intro s; simp
          | cons c a ih =>
            intro s
            rw [List.foldl_cons]
            obtain ⟨i1, i2, i3⟩ := ih (δ s c)
            refine ⟨fun h => i1 ?_, fun h => i2 ?_, fun h => i3 ?_⟩ <;> simp [δ, h]
        have cv : ∀ (c : (Fin F → Bool) × Bool) (a : List ((Fin F → Bool) × Bool)),
            colVal ((c :: a).map Prod.fst) num = (if c.1 num then 1 else 0) + 2 * colVal (a.map Prod.fst) num := by
          intro c a; rfl
        have key : ∀ (a : List ((Fin F → Bool) × Bool)) (s),
            (a.foldl δ s).2.2.2.1 = true → (a.foldl δ s).2.2.2.2 = false →
            (a.foldl δ s).2.2.1 = true →
            (s.2.1 = true → a.filterMap (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) = []
                ∧ colVal (a.map Prod.fst) num = 0) ∧
            (colVal (a.map Prod.fst) num = 0 → s.2.2.1 = true) ∧
            a.filterMap (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) =
                (Nat.bits (colVal (a.map Prod.fst) num)).map (fun b => if b then BSym.one else BSym.zero) := by
          intro a
          induction a with
          | nil => intro s h1 h2 h3; simp [colVal] at *; exact h3
          | cons c a ih =>
            intro s h1 h2 h3
            rw [List.foldl_cons] at h1 h2 h3
            obtain ⟨i1, i2, i3⟩ := ih (δ s c) h1 h2 h3
            rw [cv]
            obtain ⟨m1, m2, m3⟩ := mono a (δ s c)
            obtain ⟨c1, o⟩ := c
            cases o with
            | false =>
              have hv : c1 num = false := by
                by_contra hne
                have := m3 (by simp [δ]; right; simpa using hne)
                rw [this] at h2; cases h2
              obtain ⟨j1, j2⟩ := i1 (by simp [δ])
              refine ⟨fun _ => ?_, fun _ => ?_, ?_⟩
              · simp [hv, j2]; simpa using j1
              · have := i2 j2; simpa [δ] using this
              · rw [j2]; simp [hv]; simpa using j1
            | true =>
              have hs : s.2.1 = false := by
                by_contra hne
                have := m2 (by simp [δ]; intro _; simpa using hne)
                rw [this] at h1; cases h1
              have hl : colVal (a.map Prod.fst) num = 0 → c1 num = true := by
                intro h; have := i2 h; simpa [δ] using this
              refine ⟨fun h => (by rw [hs] at h; cases h), fun h => ?_, ?_⟩
              · exfalso
                have h0 : colVal (a.map Prod.fst) num = 0 := by omega
                simp [hl h0] at h
              · rw [List.filterMap_cons]
                simp only [if_true]
                rw [i3]
                rcases Bool.eq_false_or_eq_true (c1 num) with hc | hc
                · have : (if (c1 num = true) then 1 else 0) + 2 * colVal (a.map Prod.fst) num = 2 * colVal (a.map Prod.fst) num + 1 := by simp [hc]; ring
                  rw [this, Nat.bit1_bits]; simp [hc]
                · have hne : colVal (a.map Prod.fst) num ≠ 0 := by
                    intro h; rw [hl h] at hc; cases hc
                  have : (if (c1 num = true) then 1 else 0) + 2 * colVal (a.map Prod.fst) num = 2 * colVal (a.map Prod.fst) num := by simp [hc]
                  rw [this, Nat.bit0_bits _ hne]; simp [hc]
        have key2 : ∀ (a : List ((Fin F → Bool) × Bool)) (s),
            (a.foldl δ s).1 = false →
            a.filterMap (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) = [] := by
          intro a
          induction a with
          | nil => intro s _; rfl
          | cons c a ih =>
            intro s h
            rw [List.foldl_cons] at h
            have hc : c.2 = false := by
              by_contra hne
              have := (mono a (δ s c)).1 (by simp [δ]; right; simpa using hne)
              rw [this] at h; cases h
            rw [List.filterMap_cons]
            simp only [hc]
            exact ih _ h
        refine ⟨_, inferInstance, δ, (false, false, true, true, false),
          fun s t => s.2.2.2.1 && (if t then (!s.2.2.2.2 && s.2.2.1) else !s.1), ?_, ?_, ?_, ?_⟩
        · intro a h
          simp at h
          exact (key a _ h.1 h.2.1 h.2.2).2.2
        · intro a h
          simp at h
          exact key2 a _ h.2
        · intro r B hB
          have inv : ∀ n, let s := ((List.range n).map (fun t => ((fun i => (r i).testBit t), decide (t < Nat.size (r num))))).foldl δ (false, false, true, true, false);
              s.2.2.2.1 = true ∧ s.2.2.2.2 = false ∧ (s.2.1 = true → Nat.size (r num) < n) ∧ (Nat.size (r num) ≤ n → s.2.2.1 = true) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              intro s
              have hs : s = δ (((List.range n).map (fun t => ((fun i => (r i).testBit t), decide (t < Nat.size (r num))))).foldl δ (false, false, true, true, false)) ((fun i => (r i).testBit n), decide (n < Nat.size (r num))) := by
                simp only [s, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
              rw [hs]
              generalize ((List.range n).map (fun t => ((fun i => (r i).testBit t), decide (t < Nat.size (r num))))).foldl δ (false, false, true, true, false) = p at ih ⊢
              obtain ⟨i1, i2, i3, i4⟩ := ih
              by_cases hn : n < Nat.size (r num)
              · have he : p.2.1 = false := by
                  by_contra hne
                  have := i3 (by simpa using hne)
                  omega
                refine ⟨by simp [δ, i1, hn, he], by simp [δ, i2, hn], by simp [δ, he, hn], ?_⟩
                intro hle
                have hsz : Nat.size (r num) = n + 1 := by omega
                simp only [δ, hn, decide_true, if_true]
                by_contra hne
                have hne' : (r num).testBit n = false := by simpa using hne
                have hlt : r num < 2 ^ (n+1) := by rw [← hsz]; exact Nat.lt_size_self _
                have : r num < 2 ^ n := by
                  apply Nat.lt_pow_two_of_testBit
                  intro i hi
                  rcases Nat.lt_or_ge n i with h | h
                  · apply Nat.testBit_lt_two_pow
                    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) h)
                  · have : i = n := by omega
                    rw [this]; exact hne'
                have := Nat.size_le.mpr this
                omega
              · have ht : (r num).testBit n = false := by
                  apply Nat.testBit_lt_two_pow
                  exact Nat.size_le.mp (by omega)
                refine ⟨by simp [δ, i1, hn], by simp [δ, i2, ht], fun _ => by omega, ?_⟩
                intro _
                simp only [δ, hn, decide_false]
                exact i4 (by omega)
          obtain ⟨h1, h2, h3, h4⟩ := inv B
          have h5 := h4 (Nat.size_le.mpr hB)
          simp only [h1, h2, h5]
          rfl
        · intro r B
          have inv : ∀ n, let s := ((List.range n).map (fun t => ((fun i => (r i).testBit t), false))).foldl δ (false, false, true, true, false);
              s.2.2.2.1 = true ∧ s.1 = false := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              intro s
              have hs : s = δ (((List.range n).map (fun t => ((fun i => (r i).testBit t), false))).foldl δ (false, false, true, true, false)) ((fun i => (r i).testBit n), false) := by
                simp only [s, List.range_succ, List.map_append, List.foldl_append, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
              rw [hs]
              exact ⟨by simp [δ, ih.1], by simp [δ, ih.2]⟩
          obtain ⟨h1, h2⟩ := inv B
          simp only [h1, h2]
          rfl
      have fold_and {X : Type} (p : X → Bool) (rows : List X) (m : Bool) :
          rows.foldl (fun m r => m && p r) m = true ↔ m = true ∧ ∀ r ∈ rows, p r = true := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa
        induction rows generalizing m with
        | nil => simp
        | cons a rows ih => rw [List.foldl_cons, ih]; simp [and_assoc]
      have fold_first {X : Type} (p : X → Bool) (rows : List X) :
          (rows.foldl (fun (m : Option Bool) r => some (m.getD (p r))) none == some true) = true ↔
            ∃ a, rows.head? = some a ∧ p a = true := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and
        have h : ∀ (rows : List X) (b : Bool), rows.foldl (fun (m : Option Bool) r => some (m.getD (p r))) (some b) = some b := by
          intro rows
          induction rows with
          | nil => intro b; rfl
          | cons a rows ih => intro b; rw [List.foldl_cons]; exact ih b
        cases rows with
        | nil => simp
        | cons a rows => rw [List.foldl_cons]; simp [h]
      have fold_last {X : Type} (p : X → Bool) (rows : List X) :
          rows.foldl (fun (_ : Bool) r => p r) false = true ↔
            ∃ a, rows.getLast? = some a ∧ p a = true := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first
        induction rows using List.reverseRecOn with
        | nil => simp
        | append_singleton l x ih => simp
      have colVal_range {F : ℕ} (r : Fin F → ℕ) (i : Fin F) (B : ℕ) :
          colVal ((List.range B).map (fun t i => (r i).testBit t)) i = r i % 2 ^ B := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last
        induction B generalizing r with
        | zero => simp [colVal, Nat.mod_one]
        | succ B ih =>
          have e : (List.range (B+1)).map (fun t i => (r i).testBit t) =
              (fun i => (r i).testBit 0) :: (List.range B).map (fun t i => (r i / 2).testBit t) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            apply List.map_congr_left
            intro t _
            funext i
            simp [Nat.testBit_succ]
          rw [e]
          change (if (r i).testBit 0 then 1 else 0) + 2 * colVal ((List.range B).map (fun t i => (r i / 2).testBit t)) i = _
          rw [ih (fun i => r i / 2), pow_succ, mul_comm (2^B) 2, Nat.mod_mul]
          congr 1
          rcases Nat.mod_two_eq_zero_or_one (r i) with h | h <;> simp [Nat.testBit_zero, h]
      have le_fmax {X : Type} (f : X → ℕ) (rows : List X) : ∀ r ∈ rows, f r ≤ (rows.map f).foldr max 0 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range
        induction rows with
        | nil => simp
        | cons a rows ih =>
          intro r hr
          rw [List.map_cons, List.foldr_cons]
          rcases List.mem_cons.mp hr with h | h
          · rw [h]; exact le_max_left _ _
          · exact le_trans (ih r h) (le_max_right _ _)
      have poly_bound (n k l : ℕ) (hn : 2 ≤ n) (hl : l ≤ n ^ k + k) :
          l * (n ^ k + k + 1) ≤ n ^ (2 * k + 3) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax
        have h1 : k ≤ n ^ k := (Nat.lt_pow_self (by omega)).le
        have h2 : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
        have h3 : l ≤ 2 * n ^ k := by omega
        have h4 : n ^ k + k + 1 ≤ 4 * n ^ k := by omega
        calc l * (n ^ k + k + 1) ≤ (2 * n ^ k) * (4 * n ^ k) := Nat.mul_le_mul h3 h4
          _ = 2 ^ 3 * (n ^ k * n ^ k) := by ring
          _ ≤ n ^ 3 * (n ^ k * n ^ k) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 3)
          _ = n ^ (2 * k + 3) := by ring
      have pair_dfa {F : ℕ} (C R : (Fin F → ℕ) → (Fin F → ℕ) → Prop) (hC : Lin2 C) (hR : Lin2 R) :
          ∃ (Q : Type) (_ : Fintype Q) (δ : Q → Option ((Fin F → Bool) × Bool) → Option ((Fin F → Bool) × Bool) → Q)
            (q0 : Bool → Q) (acc : Q → Bool),
            ∀ (a b : List ((Fin F → Bool) × Bool)) (N : ℕ) (β : Bool), a.length ≤ N → b.length ≤ N →
              (acc ((List.range N).foldl (fun q t => δ q (a[t]?) (b[t]?)) (q0 β)) = true ↔
                R (colVal (a.map Prod.fst)) (colVal (b.map Prod.fst)) ∧
                (β = true → C (colVal (a.map Prod.fst)) (colVal (b.map Prod.fst)))) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound
        obtain ⟨QC, fC, δC, c0, accC, hC⟩ := lin_dfa C hC
        obtain ⟨QR, fR, δR, r0, accR, hR⟩ := lin_dfa R hR
        let δ : QC × QR × Bool → Option ((Fin F → Bool) × Bool) → Option ((Fin F → Bool) × Bool) → QC × QR × Bool :=
          fun q a b => (δC q.1 (a.map Prod.fst) (b.map Prod.fst), δR q.2.1 (a.map Prod.fst) (b.map Prod.fst), q.2.2)
        refine ⟨QC × QR × Bool, inferInstance, δ, fun β => (c0, r0, β), fun q => accR q.2.1 && (!q.2.2 || accC q.1), ?_⟩
        intro a b N β ha hb
        have pf : ∀ (l : List ℕ) c r, l.foldl (fun q t => δ q a[t]? b[t]?) (c, r, β) =
            (l.foldl (fun q t => δC q ((a.map Prod.fst)[t]?) ((b.map Prod.fst)[t]?)) c,
             l.foldl (fun q t => δR q ((a.map Prod.fst)[t]?) ((b.map Prod.fst)[t]?)) r, β) := by
          intro l
          induction l with
          | nil => intro c r; rfl
          | cons t l ih =>
            intro c r
            rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.getElem?_map, List.getElem?_map]
            exact ih _ _
        rw [pf]
        have h1 := hC (a.map Prod.fst) (b.map Prod.fst) N (by simpa using ha) (by simpa using hb)
        have h2 := hR (a.map Prod.fst) (b.map Prod.fst) N (by simpa using ha) (by simpa using hb)
        rw [← h1, ← h2]
        cases β <;> simp
      have emit_rows {F : ℕ} (flag num : Fin F) (em : ((Fin F → Bool) × Bool) ⊕ Bool → Option BSym)
          (hem1 : ∀ c, em (Sum.inl c) = if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none)
          (hem2 : ∀ t, em (Sum.inr t) = if t then some BSym.sep else none)
          (rows : List (List ((Fin F → Bool) × Bool) × Bool))
          (hf : ∀ r ∈ rows, (colVal (r.1.map Prod.fst) flag = 1 ↔ r.2 = true))
          (ho : ∀ r ∈ rows, r.1.filterMap (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) =
            if r.2 then (Nat.bits (colVal (r.1.map Prod.fst) num)).map (fun b => if b then BSym.one else BSym.zero) else []) :
          (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).filterMap em =
            encNats (((rows.map (fun r => colVal (r.1.map Prod.fst))).filter (fun r => r flag = 1)).map (fun r => r num)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa
        have hem1' : em ∘ Sum.inl = (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none) := funext hem1
        induction rows with
        | nil => rfl
        | cons r rows ih =>
          have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (fun x hx => ho x (List.mem_cons_of_mem _ hx))
          have hf' := hf r List.mem_cons_self
          have ho' := ho r List.mem_cons_self
          rw [List.flatMap_cons, List.filterMap_append, List.filterMap_append, List.filterMap_map, hem1', ho', ih', List.map_cons]
          rcases Bool.eq_false_or_eq_true r.2 with h | h
          · have h1 := hf'.mpr h
            rw [List.filter_cons_of_pos (by simpa using h1), List.map_cons]
            simp [h, hem2, encNats, encNat]
          · have h1 : ¬ colVal (r.1.map Prod.fst) flag = 1 := by rw [hf', h]; simp
            rw [List.filter_cons_of_neg (by simpa using h1)]
            simp [h, hem2]
      have master {F : ℕ} (flag num : Fin F) (A Z : (Fin F → ℕ) → Prop)
          (C R : (Fin F → ℕ) → (Fin F → ℕ) → Prop) (hA : Lin2 (fun x _ => A x)) (hZ : Lin2 (fun x _ => Z x))
          (hC : Lin2 C) (hR : Lin2 R) (k : ℕ)
          (hsound : ∀ w : List BSym, 2 ≤ w.length → (∃ recs : List (Fin F → ℕ),
            (∃ a, recs.head? = some a ∧ A a) ∧ (∃ z, recs.getLast? = some z ∧ Z z) ∧
            recs.IsChain C ∧ (∀ a ∈ recs, ∀ b ∈ recs, R a b) ∧
            w = encNats ((recs.filter (fun r => r flag = 1)).map (fun r => r num))) →
            w ∈ MasterLang flag num A Z C R k) :
          MasterLang flag num A Z C R k ∈ NP BSym := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress run_one
        classical
        obtain ⟨QA, fA, δA, qA, accA, hA⟩ := lin_one A hA
        obtain ⟨QZ, fZ, δZ, qZ, accZ, hZ⟩ := lin_one Z hZ
        obtain ⟨Qf, ff, δf, qf, accf, hf⟩ := lin_one (fun x : Fin F → ℕ => x flag = 1) (lin_flag flag)
        obtain ⟨Qo, fo, δo, qo, acco, ho1, ho2, ho3, ho4⟩ := out_dfa num
        obtain ⟨Qp, fp, δp, qp, accp, hp⟩ := pair_dfa C R hC hR
        let em : ((Fin F → Bool) × Bool) ⊕ Bool → Option BSym :=
          Sum.elim (fun c => if c.2 then some (if c.1 num then BSym.one else BSym.zero) else none)
            (fun t => if t then some BSym.sep else none)
        obtain ⟨L1, s1, h1⟩ := SD_rows (T := Bool) δA qA (fun q _ => accA q) (fun (m : Option Bool) b => some (m.getD b)) none (fun m => m == some true)
        obtain ⟨L2, s2, h2⟩ := SD_rows (T := Bool) δZ qZ (fun q _ => accZ q) (fun (_ : Bool) b => b) false id
        obtain ⟨L3, s3, h3⟩ := SD_rows (T := Bool) δf qf (fun q t => accf q == t) (fun (m : Bool) b => m && b) true id
        obtain ⟨L4, s4, h4⟩ := SD_rows (T := Bool) δo qo acco (fun (m : Bool) b => m && b) true id
        obtain ⟨L5, s5, h5⟩ := SD_len (Y := ((Fin F → Bool) × Bool) ⊕ Bool)
        obtain ⟨L6, s6, h6⟩ := SD_emit em
        have s7 := SD_pairs (T := Bool) δp qp accp
        have h1' : ∀ (w : List BSym) (rows : List (List ((Fin F → Bool) × Bool) × Bool)), _ ↔ _ :=
          fun w rows => (h1 w rows).trans (fold_first (fun r : List ((Fin F → Bool) × Bool) × Bool => accA (r.1.foldl δA qA)) rows)
        have h2' : ∀ (w : List BSym) (rows : List (List ((Fin F → Bool) × Bool) × Bool)), _ ↔ _ :=
          fun w rows => (h2 w rows).trans (fold_last (fun r : List ((Fin F → Bool) × Bool) × Bool => accZ (r.1.foldl δZ qZ)) rows)
        have h3' : ∀ (w : List BSym) (rows : List (List ((Fin F → Bool) × Bool) × Bool)), _ ↔ _ :=
          fun w rows => (h3 w rows).trans (fold_and (fun r : List ((Fin F → Bool) × Bool) × Bool => accf (r.1.foldl δf qf) == r.2) rows true)
        have h4' : ∀ (w : List BSym) (rows : List (List ((Fin F → Bool) × Bool) × Bool)), _ ↔ _ :=
          fun w rows => (h4 w rows).trans (fold_and (fun r : List ((Fin F → Bool) × Bool) × Bool => acco (r.1.foldl δo qo) r.2) rows true)
        have hem : ∀ (rows : List (List ((Fin F → Bool) × Bool) × Bool)),
            (∀ r ∈ rows, (accf (r.1.foldl δf qf) == r.2) = true) → (∀ r ∈ rows, acco (r.1.foldl δo qo) r.2 = true) →
            (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).filterMap em =
            encNats (((rows.map (fun r => colVal (r.1.map Prod.fst))).filter (fun r => r flag = 1)).map (fun r => r num)) := by
          intro rows r3 r4
          refine emit_rows flag num em (fun _ => rfl) (fun _ => rfl) rows ?_ ?_
          · intro r hr
            have := r3 r hr
            rw [beq_iff_eq] at this
            rw [← this]; exact (hf r.1).symm
          · intro r hr
            have := r4 r hr
            rcases Bool.eq_false_or_eq_true r.2 with h | h
            · rw [h] at this; rw [h, ho1 _ this]; rfl
            · rw [h] at this; rw [h, ho2 _ this]; rfl
        have hS := SD_inter _ _ s7 (SD_inter _ _ s1 (SD_inter _ _ s2 (SD_inter _ _ s3 (SD_inter _ _ s4 (SD_inter _ _ s5 s6)))))
        set L7 := { s : List (Option (BSym ⊕ (((Fin F → Bool) × Bool) ⊕ Bool))) | ∃ (w : List BSym) (rows : List (List ((Fin F → Bool) × Bool) × Bool)),
            s = w.map (some ∘ Sum.inl) ++
              none :: (rows.flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2])).map (some ∘ Sum.inr) ∧
            ∀ (i j : ℕ) (hi : i < rows.length) (hj : j < rows.length),
              accp ((List.range ((rows.map (fun r => r.1.length)).foldr max 0)).foldl
                (fun q t => δp q (rows[i].1[t]?) (rows[j].1[t]?)) (qp (decide (j = i + 1)))) = true } with hL7
        set L := L7 ∩ (L1 ∩ (L2 ∩ (L3 ∩ (L4 ∩ (L5 ∩ L6))))) with hL
        refine ⟨((Fin F → Bool) × Bool) ⊕ Bool, inferInstance, ⟨Sum.inr true⟩,
          fun w y => (w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)) ∈ L, 2 * k + 3, ?_, ?_⟩
        · have e : checkLang (fun (w : List BSym) (y : List (((Fin F → Bool) × Bool) ⊕ Bool)) =>
              (w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)) ∈ L) = L := by
            ext s
            constructor
            · rintro ⟨w, y, h, rfl⟩; exact h
            · intro h
              obtain ⟨w, rows, rfl, _⟩ := h.1
              exact ⟨w, _, h, rfl⟩
          rw [e]
          exact sweep_P _ hS
        · intro w
          constructor
          · rintro ⟨hw, recs, hlen, hbd, ⟨a, ha, hAa⟩, ⟨z, hz, hZz⟩, hch, hRR, hwe⟩
            set B := w.length ^ k + k with hB
            let row : (Fin F → ℕ) → List ((Fin F → Bool) × Bool) × Bool := fun r =>
              ((List.range B).map (fun t => ((fun i => (r i).testBit t), if r flag = 1 then decide (t < Nat.size (r num)) else false)),
                decide (r flag = 1))
            have hval : ∀ r ∈ recs, colVal ((row r).1.map Prod.fst) = r := by
              intro r hr
              funext i
              simp only [row, List.map_map, Function.comp_def]
              rw [colVal_range, Nat.mod_eq_of_lt (hbd r hr i)]
            have r3 : ∀ x ∈ recs.map row, (accf (x.1.foldl δf qf) == x.2) = true := by
              intro x hx
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              have := hf (row r).1
              rw [hval r hr] at this
              rw [beq_iff_eq]
              show _ = decide (r flag = 1)
              rw [Bool.eq_iff_iff, this]; simp
            have r4 : ∀ x ∈ recs.map row, acco (x.1.foldl δo qo) x.2 = true := by
              intro x hx
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              by_cases h : r flag = 1
              · simp only [row, h, if_true, decide_true]
                exact ho3 r B (hbd r hr num)
              · simp only [row, h, if_false, decide_false]
                exact ho4 r B
            have hvals : (recs.map row).map (fun r => colVal (r.1.map Prod.fst)) = recs := by
              rw [List.map_map]
              conv_rhs => rw [← List.map_id recs]
              apply List.map_congr_left
              intro r hr
              exact hval r hr
            refine ⟨(recs.map row).flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2]), ?_, ?_⟩
            · have e : ((recs.map row).flatMap (fun r => r.1.map Sum.inl ++ [Sum.inr r.2]) : List (((Fin F → Bool) × Bool) ⊕ Bool)).length
                  = recs.length * (B + 1) := by
                rw [List.flatMap_map, List.length_flatMap]
                simp [row]
              rw [e]
              exact poly_bound _ k _ hw hlen
            · refine ⟨⟨w, recs.map row, rfl, ?_⟩, (h1' _ _).mpr ?_, (h2' _ _).mpr ?_, (h3' _ _).mpr ⟨rfl, r3⟩,
                (h4' _ _).mpr ⟨rfl, r4⟩, (h5 _ _).mpr hw, (h6 _ _).mpr ?_⟩
              · intro i j hi hj
                have hi' : i < recs.length := by simpa using hi
                have hj' : j < recs.length := by simpa using hj
                rw [hp _ _ _ _ (le_fmax (fun r : List ((Fin F → Bool) × Bool) × Bool => r.1.length) _ _ (List.getElem_mem hi))
                  (le_fmax (fun r : List ((Fin F → Bool) × Bool) × Bool => r.1.length) _ _ (List.getElem_mem hj))]
                rw [List.getElem_map, List.getElem_map, hval _ (List.getElem_mem hi'), hval _ (List.getElem_mem hj')]
                refine ⟨hRR _ (List.getElem_mem hi') _ (List.getElem_mem hj'), fun h => ?_⟩
                have h' : j = i + 1 := by simpa using h
                subst h'
                exact List.isChain_iff_getElem.mp hch i hj'
              · refine ⟨row a, by rw [List.head?_map, ha]; rfl, ?_⟩
                rw [hA, hval a (List.mem_of_mem_head? ha)]; exact hAa
              · refine ⟨row z, by rw [List.getLast?_map, hz]; rfl, ?_⟩
                rw [hZ, hval z (List.mem_of_mem_getLast? hz)]; exact hZz
              · rw [hem _ r3 r4, hvals]; exact hwe
          · rintro ⟨y, _, ⟨w', rows, hs, hpr⟩, m1, m2, m3, m4, m5, m6⟩
            have hww := rend_w _ _ _ _ hs
            subst hww
            rw [hs] at m1 m2 m3 m4 m5 m6
            have n1 := (h1' _ _).mp m1
            have n2 := (h2' _ _).mp m2
            have n3 := ((h3' _ _).mp m3).2
            have n4 := ((h4' _ _).mp m4).2
            have n5 := (h5 _ _).mp m5
            have n6 := (h6 _ _).mp m6
            rw [hem _ n3 n4] at n6
            have key : ∀ (i j : ℕ) (hi : i < rows.length) (hj : j < rows.length), _ ∧ _ := fun i j hi hj =>
              (hp _ _ _ _ (le_fmax (fun r : List ((Fin F → Bool) × Bool) × Bool => r.1.length) _ _ (List.getElem_mem hi))
                  (le_fmax (fun r : List ((Fin F → Bool) × Bool) × Bool => r.1.length) _ _ (List.getElem_mem hj))).mp (hpr i j hi hj)
            refine hsound w n5 ⟨_, ?_, ?_, ?_, ?_, n6⟩
            · obtain ⟨a, ha, haA⟩ := n1
              exact ⟨_, by rw [List.head?_map, ha]; rfl, (hA _).mp haA⟩
            · obtain ⟨a, ha, haA⟩ := n2
              exact ⟨_, by rw [List.getLast?_map, ha]; rfl, (hZ _).mp haA⟩
            · rw [List.isChain_iff_getElem]
              intro i hi
              have hi' : i + 1 < rows.length := by simpa using hi
              rw [List.getElem_map, List.getElem_map]
              exact (key i (i+1) (by omega) hi').2 (by simp)
            · intro a ha b hb
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
              obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hb
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
              exact (key i j hi hj).1
      let keyOf (x : (Fin 28 → ℕ)) : (ℕ × ℕ × ℕ) := (x 0, x 1, x 2)
      let keys (n : ℕ) (M L : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
        (0,0,0) :: (1,0,0) ::
        ((List.range n).flatMap (fun j => (2,j,0) :: (3,j,0) :: (4,j,0) ::
            ((List.range (M j)).flatMap (fun r => [(5,j,r),(6,j,r),(7,j,r)]) ++ [(5,j,M j)])) ++ ((2,n,0) ::
        ((List.range n).flatMap (fun j => (8,j,0) ::
            ((List.range n).flatMap (fun k => [(9,j,k),(10,j,k)]) ++ [(9,j,n)])) ++ ((8,n,0) ::
        ((List.range n).flatMap (fun j => [(11,j,0),(12,j,0),(13,j,0)]) ++ ((11,n,0) :: (14,0,0) :: (15,0,0) ::
        ((List.range n).flatMap (fun j => (16,j,0) ::
            ((List.range (L j)).map (fun t => (17,j,t)) ++ [(17,j,L j)])) ++ [(16,n,0),(18,0,0)])))))))
      let CSpec (x y : (Fin 28 → ℕ)) : Prop :=
        (x 0 = 0 → y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 1 → y 0 = 2 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 2 → x 1 + 1 ≤ x 5 → y 0 = 3 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 2 → x 5 ≤ x 1 → y 0 = 8 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 3 → y 0 = 4 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 4 → y 0 = 5 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 5 → x 2 + 1 ≤ x 9 → y 0 = 6 ∧ y 1 = x 1 ∧ y 2 = x 2) ∧
        (x 0 = 5 → x 9 ≤ x 2 → y 0 = 2 ∧ y 1 = x 1 + 1 ∧ y 2 = 0) ∧
        (x 0 = 6 → y 0 = 7 ∧ y 1 = x 1 ∧ y 2 = x 2) ∧
        (x 0 = 7 → y 0 = 5 ∧ y 1 = x 1 ∧ y 2 = x 2 + 1) ∧
        (x 0 = 8 → x 1 + 1 ≤ x 5 → y 0 = 9 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 8 → x 5 ≤ x 1 → y 0 = 11 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 9 → x 2 + 1 ≤ x 5 → y 0 = 10 ∧ y 1 = x 1 ∧ y 2 = x 2) ∧
        (x 0 = 9 → x 5 ≤ x 2 → y 0 = 8 ∧ y 1 = x 1 + 1 ∧ y 2 = 0) ∧
        (x 0 = 10 → y 0 = 9 ∧ y 1 = x 1 ∧ y 2 = x 2 + 1) ∧
        (x 0 = 11 → x 1 + 1 ≤ x 5 → y 0 = 12 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 11 → x 5 ≤ x 1 → y 0 = 14 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 12 → y 0 = 13 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 13 → y 0 = 11 ∧ y 1 = x 1 + 1 ∧ y 2 = 0) ∧
        (x 0 = 14 → y 0 = 15 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 15 → y 0 = 16 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 16 → x 1 + 1 ≤ x 5 → y 0 = 17 ∧ y 1 = x 1 ∧ y 2 = 0) ∧
        (x 0 = 16 → x 5 ≤ x 1 → y 0 = 18 ∧ y 1 = 0 ∧ y 2 = 0) ∧
        (x 0 = 17 → x 2 + 1 ≤ x 10 → y 0 = 17 ∧ y 1 = x 1 ∧ y 2 = x 2 + 1) ∧
        (x 0 = 17 → x 10 ≤ x 2 → y 0 = 16 ∧ y 1 = x 1 + 1 ∧ y 2 = 0) ∧
        x 0 ≤ 17
      let ASpec (x : (Fin 28 → ℕ)) : Prop := x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0
      let ZSpec (x : (Fin 28 → ℕ)) : Prop := x 0 = 18 ∧ x 1 = 0 ∧ x 2 = 0
      let R0 (lmax : Prop) (x y : (Fin 28 → ℕ)) : Prop :=
        -- globals
        (x 5 = y 5 ∧ x 6 = y 6 ∧ x 7 = y 7 ∧ x 8 = y 8 ∧ x 27 = y 27) ∧
        -- per job
        (x 1 = y 1 → x 9 = y 9 ∧ x 10 = y 10 ∧ x 11 = y 11 ∧ x 12 = y 12 ∧ x 13 = y 13 ∧ x 14 = y 14 ∧
          x 15 = y 15 ∧ x 16 = y 16 ∧ x 17 = y 17 ∧ x 18 = y 18 ∧ x 19 = y 19) ∧
        -- per op
        (5 ≤ x 0 → x 0 ≤ 7 → 5 ≤ y 0 → y 0 ≤ 7 → x 1 = y 1 → x 2 = y 2 → x 20 = y 20 ∧ x 21 = y 21 ∧ x 22 = y 22) ∧
        -- numbers
        (x 0 = 0 → x 3 = x 5) ∧ (x 0 = 1 → x 3 = x 6) ∧ (x 0 = 3 → x 3 = x 11) ∧ (x 0 = 4 → x 3 = x 9) ∧
        (x 0 = 6 → x 3 = x 20) ∧ (x 0 = 7 → x 3 = x 21) ∧ (x 0 = 10 → x 3 ≤ 1) ∧
        (x 0 = 12 → x 3 = x 12) ∧ (x 0 = 13 → x 3 = x 13) ∧ (x 0 = 14 → x 3 = x 7) ∧ (x 0 = 15 → x 3 = x 8) ∧
        -- matrix entries: equal keys, equal value
        (x 0 = 10 → y 0 = 10 → x 1 = y 1 → x 2 = y 2 → x 3 = y 3) ∧
        -- flag
        ((x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 3 ∨ x 0 = 4 ∨ x 0 = 6 ∨ x 0 = 7 ∨ x 0 = 10 ∨ x 0 = 12 ∨ x 0 = 13 ∨ x 0 = 15 ∨
          (x 0 = 14 ∧ lmax)) → x 4 = 1) ∧
        ((x 0 = 2 ∨ x 0 = 5 ∨ x 0 = 8 ∨ x 0 = 9 ∨ x 0 = 11 ∨ x 0 = 16 ∨ x 0 = 17 ∨ x 0 = 18 ∨ (x 0 = 14 ∧ ¬ lmax)) → x 4 = 0) ∧
        -- prefix sums
        (x 0 = 5 → x 2 = 0 → x 23 = 0) ∧
        (x 0 = 7 → y 0 = 5 → x 1 = y 1 → y 2 = x 2 + 1 → y 23 = x 23 + x 21) ∧
        (x 0 = 5 → y 0 = 7 → x 1 = y 1 → x 2 = y 2 → x 23 = y 23)
      let R1 (P : Problem) (x y : (Fin 28 → ℕ)) : Prop :=
        1 ≤ x 6 ∧ (∀ c, P.machines = .fixed c → x 6 = c) ∧ (x 0 = 6 → x 20 + 1 ≤ x 6) ∧
        (x 6 = 1 → x 0 = 4 → x 9 = 1) ∧
        (2 ≤ x 6 → (P.shopKind = .flow ∨ P.shopKind = .permutation) → (x 0 = 4 → x 9 = x 6) ∧ (x 0 = 6 → x 20 = x 2)) ∧
        (2 ≤ x 6 → P.shopKind = .identical → (x 0 = 4 → x 9 = 1) ∧ (x 0 = 6 → x 20 = 0)) ∧
        (Feature.releaseAll ∉ P.parameters → Feature.releaseLast ∈ P.parameters → x 0 = 3 → x 1 + 2 ≤ x 5 → x 11 = 0) ∧
        (Feature.releaseAll ∉ P.parameters → Feature.releaseLast ∉ P.parameters → x 0 = 3 → x 11 = 0) ∧
        -- acyclicity by ranks
        (x 0 = 10 → x 3 = 1 → y 0 = 2 → y 1 = x 2 → x 16 + 1 ≤ y 16) ∧
        (Feature.precedence ∉ P.parameters → Feature.tree ∈ P.parameters → x 0 = 10 → y 0 = 10 → x 3 = 1 → y 3 = 1 →
          (x 27 = 0 → x 2 = y 2 → x 1 = y 1) ∧ (1 ≤ x 27 → x 1 = y 1 → x 2 = y 2)) ∧
        (Feature.precedence ∉ P.parameters → Feature.tree ∉ P.parameters → x 0 = 10 → x 3 = 0) ∧
        (∀ f ∈ P.parameters, ∀ b, f = Feature.operations b → x 0 = 4 → x 9 ≤ b) ∧
        (∀ f ∈ P.parameters, ∀ b, f = Feature.processing b → x 0 = 7 → 1 ≤ x 21 ∧ x 21 ≤ b) ∧
        (Feature.unitWeights ∈ P.parameters → x 0 = 12 → x 12 = 1)
      let R2 (P : Problem) (x y : (Fin 28 → ℕ)) : Prop :=
        (x 0 = 7 → x 11 ≤ x 22) ∧
        (x 0 = 7 → y 0 = 7 → x 1 = y 1 → y 2 = x 2 + 1 → x 22 + x 21 ≤ y 22) ∧
        (P.shopKind = .identical → x 0 = 2 → x 1 + 1 ≤ x 5 → x 18 + 1 ≤ x 6) ∧
        (P.shopKind = .identical → x 0 = 7 → y 0 = 7 → ¬ (x 1 = y 1 ∧ x 2 = y 2) → x 18 = y 18 →
          x 22 + x 21 ≤ y 22 ∨ y 22 + y 21 ≤ x 22) ∧
        (P.shopKind ≠ .identical → x 0 = 7 → y 0 = 7 → ¬ (x 1 = y 1 ∧ x 2 = y 2) → x 20 = y 20 →
          x 22 + x 21 ≤ y 22 ∨ y 22 + y 21 ≤ x 22) ∧
        (x 0 = 10 → x 3 = 1 → y 0 = 7 → y 1 = x 2 → x 15 ≤ y 22) ∧
        (x 0 = 7 → x 22 + x 21 ≤ x 15) ∧
        (x 0 = 7 → x 2 = 0 → x 22 = x 14) ∧
        (Feature.noWait ∈ P.parameters → x 0 = 5 → x 2 = x 9 → 1 ≤ x 9 → x 15 = x 14 + x 23) ∧
        (P.shopKind = .permutation → x 0 = 2 → y 0 = 2 → x 1 + 1 ≤ x 5 → y 1 + 1 ≤ y 5 → x 17 = y 17 → x 1 = y 1) ∧
        (P.shopKind = .permutation → x 0 = 7 → y 0 = 7 → x 17 + 1 ≤ y 17 → x 20 = y 20 → x 22 + x 21 ≤ y 22) ∧
        (Feature.deadlines ∈ P.parameters → x 0 = 2 → x 1 + 1 ≤ x 5 → x 15 ≤ x 13)
      let R3 (P : Problem) (x y : (Fin 28 → ℕ)) : Prop :=
        (P.criterion = .cmax → x 0 = 2 → x 1 + 1 ≤ x 5 → x 15 ≤ x 8) ∧
        (P.criterion = .lmax → x 7 ≤ 1 ∧ (x 7 = 1 → 1 ≤ x 8)) ∧
        (P.criterion = .lmax → x 0 = 2 → x 1 + 1 ≤ x 5 → (x 7 = 0 → x 15 ≤ x 13 + x 8) ∧ (x 7 = 1 → x 15 + x 8 ≤ x 13)) ∧
        (P.criterion = .sumWC → x 0 = 2 → x 1 + 1 ≤ x 5 → x 15 ≤ x 19) ∧
        (P.criterion = .sumWT → x 0 = 2 → x 1 + 1 ≤ x 5 → x 15 ≤ x 13 + x 19) ∧
        (P.criterion = .sumWU → x 0 = 2 → x 1 + 1 ≤ x 5 → x 15 ≤ x 13 ∨ 1 ≤ x 19) ∧
        ((P.criterion = .sumWC ∨ P.criterion = .sumWT ∨ P.criterion = .sumWU) → x 0 = 16 → x 1 = x 5 → x 26 ≤ x 8) ∧
        (x 0 = 16 → x 1 = 0 → x 26 = 0) ∧
        (x 0 = 16 → y 0 = 17 → x 1 = y 1 → y 2 = 0 → y 26 = x 26 ∧ y 24 = y 12 ∧ y 25 = y 19) ∧
        (x 0 = 17 → y 0 = 17 → x 1 = y 1 → y 2 = x 2 + 1 → y 25 = x 25 + x 25 ∧
          ((x 24 = y 24 + y 24 ∧ y 26 = x 26) ∨ (x 24 = y 24 + y 24 + 1 ∧ y 26 = x 26 + x 25))) ∧
        (x 0 = 17 → x 2 = x 10 → x 24 = 0) ∧
        (x 0 = 17 → x 2 = x 10 → y 0 = 16 → y 1 = x 1 + 1 → y 26 = x 26)
      let RSpec (P : Problem) (x y : (Fin 28 → ℕ)) : Prop := R0 (P.criterion = .lmax) x y ∧ R1 P x y ∧ R2 P x y ∧ R3 P x y
      let gKey (lm : Bool) (key : (ℕ × ℕ × ℕ)) : Bool :=
        decide (key.1 = 0 ∨ key.1 = 1 ∨ key.1 = 3 ∨ key.1 = 4 ∨ key.1 = 6 ∨ key.1 = 7 ∨ key.1 = 10 ∨ key.1 = 12 ∨
          key.1 = 13 ∨ key.1 = 15 ∨ (key.1 = 14 ∧ lm = true))
      let yOf (k : Criterion) (s a : ℕ) : Bound k :=
        match k with
        | .lmax => (if s = 1 then -(a : ℤ) else (a : ℤ))
        | .cmax => a
        | .sumWC => a
        | .sumWT => a
        | .sumWU => a
      let fOf (lm : Bool) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (key : (ℕ × ℕ × ℕ)) : (Fin 28 → ℕ) :=
        let K := key.1
        let J := key.2.1
        let T := key.2.2
        ![K, J, T,
          (if K = 0 then n else if K = 1 then m else if K = 3 then Rel J else if K = 4 then M J else
            if K = 6 then Mch J T else if K = 7 then Pr J T else if K = 10 then X J T else if K = 12 then Wt J else
            if K = 13 then D J else if K = 14 then Ys else if K = 15 then Ya else 0),
          (if gKey lm key then 1 else 0), n, m, Ys, Ya, M J, L J, Rel J, Wt J, D J, B J, Cc J, Rank J, Pos J, Asg J, VV J,
          Mch J T, Pr J T, St J T, ∑ r ∈ Finset.range T, Pr J r,
          Wt J / 2 ^ T, VV J * 2 ^ T, (∑ j ∈ Finset.range J, Wt j * VV j) + (Wt J % 2 ^ T) * VV J, Gt]
      let NH (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ) : Prop :=
        (1 ≤ m ∧ (∀ c, P.machines = .fixed c → m = c) ∧ (∀ j < n, ∀ r < M j, Mch j r < m) ∧
          (m = 1 → ∀ j < n, M j = 1) ∧
          (2 ≤ m → (P.shopKind = .flow ∨ P.shopKind = .permutation) → ∀ j < n, M j = m ∧ ∀ r < M j, Mch j r = r) ∧
          (2 ≤ m → P.shopKind = .identical → ∀ j < n, M j = 1 ∧ ∀ r < M j, Mch j r = 0) ∧
          (Feature.releaseAll ∉ P.parameters → Feature.releaseLast ∈ P.parameters → ∀ j, j + 1 < n → Rel j = 0) ∧
          (Feature.releaseAll ∉ P.parameters → Feature.releaseLast ∉ P.parameters → ∀ j < n, Rel j = 0) ∧
          (∀ j < n, ∀ k < n, X j k ≤ 1) ∧
          (∀ j < n, ∀ k < n, X j k = 1 → Rank j < Rank k) ∧
          (Feature.precedence ∉ P.parameters → Feature.tree ∈ P.parameters →
            (Gt = 0 → ∀ j < n, ∀ j' < n, ∀ k < n, X j k = 1 → X j' k = 1 → j = j') ∧
            (1 ≤ Gt → ∀ j < n, ∀ k < n, ∀ k' < n, X j k = 1 → X j k' = 1 → k = k')) ∧
          (Feature.precedence ∉ P.parameters → Feature.tree ∉ P.parameters → ∀ j < n, ∀ k < n, X j k = 0) ∧
          (∀ b, Feature.operations b ∈ P.parameters → ∀ j < n, M j ≤ b) ∧
          (∀ b, Feature.processing b ∈ P.parameters → ∀ j < n, ∀ r < M j, 1 ≤ Pr j r ∧ Pr j r ≤ b) ∧
          (Feature.unitWeights ∈ P.parameters → ∀ j < n, Wt j = 1)) ∧
        ((∀ j < n, ∀ r < M j, Rel j ≤ St j r) ∧
          (∀ j < n, ∀ r, r + 1 < M j → St j r + Pr j r ≤ St j (r + 1)) ∧
          (P.shopKind = .identical → ∀ j < n, Asg j < m) ∧
          (P.shopKind = .identical → ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', ¬ (j = j' ∧ r = r') → Asg j = Asg j' →
            St j r + Pr j r ≤ St j' r' ∨ St j' r' + Pr j' r' ≤ St j r) ∧
          (P.shopKind ≠ .identical → ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', ¬ (j = j' ∧ r = r') → Mch j r = Mch j' r' →
            St j r + Pr j r ≤ St j' r' ∨ St j' r' + Pr j' r' ≤ St j r) ∧
          (∀ j < n, ∀ k < n, X j k = 1 → ∀ r < M k, Cc j ≤ St k r) ∧
          (∀ j < n, ∀ r < M j, St j r + Pr j r ≤ Cc j) ∧
          (∀ j < n, 0 < M j → St j 0 = B j) ∧
          (Feature.noWait ∈ P.parameters → ∀ j < n, 1 ≤ M j → Cc j = B j + ∑ r ∈ Finset.range (M j), Pr j r) ∧
          (P.shopKind = .permutation → ∀ j < n, ∀ j' < n, Pos j = Pos j' → j = j') ∧
          (P.shopKind = .permutation → ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', Pos j < Pos j' → Mch j r = Mch j' r' →
            St j r + Pr j r ≤ St j' r') ∧
          (Feature.deadlines ∈ P.parameters → ∀ j < n, Cc j ≤ D j)) ∧
        ((P.criterion = .cmax → ∀ j < n, Cc j ≤ Ya) ∧
          (P.criterion = .lmax → Ys ≤ 1 ∧ (Ys = 1 → 1 ≤ Ya)) ∧
          (P.criterion = .lmax → ∀ j < n, (Ys = 0 → Cc j ≤ D j + Ya) ∧ (Ys = 1 → Cc j + Ya ≤ D j)) ∧
          (P.criterion = .sumWC → ∀ j < n, Cc j ≤ VV j) ∧
          (P.criterion = .sumWT → ∀ j < n, Cc j ≤ D j + VV j) ∧
          (P.criterion = .sumWU → ∀ j < n, Cc j ≤ D j ∨ 1 ≤ VV j) ∧
          ((P.criterion = .sumWC ∨ P.criterion = .sumWT ∨ P.criterion = .sumWU) → ∑ j ∈ Finset.range n, Wt j * VV j ≤ Ya)) ∧
        (∀ j, Wt j < 2 ^ L j)
      let Link {n m : ℕ} (P : Problem) (I : Instance n m) (y : Bound P.criterion) (Ys Ya : ℕ) (M Rel Wt D : ℕ → ℕ)
          (Mch Pr X : ℕ → ℕ → ℕ) : Prop :=
        (∀ j : Fin n, M j = (I.shop.ops j).length ∧ Rel j = I.shop.release j ∧ Wt j = I.weight j ∧ D j = I.due j) ∧
        (∀ (j : Fin n) (r : ℕ) (h : r < (I.shop.ops j).length), Mch j r = ((I.shop.ops j)[r]).1.val ∧ Pr j r = ((I.shop.ops j)[r]).2) ∧
        (∀ j k : Fin n, ((j, k) ∈ I.shop.prec → X j k = 1) ∧ ((j, k) ∉ I.shop.prec → X j k = 0)) ∧
        y = yOf P.criterion Ys Ya ∧ thresholdNumbers P.criterion y = (if P.criterion = .lmax then [Ys] else []) ++ [Ya]
      have Lin2_natle {F : ℕ} {φ ψ : (Fin F → ℕ) → (Fin F → ℕ) → ℕ} (h : LinF (fun x y => (φ x y : ℤ)))
          (h' : LinF (fun x y => (ψ x y : ℤ))) : Lin2 (fun x y => φ x y ≤ ψ x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master
        simpa only [Nat.cast_le] using Lin2_le h h'
      have Lin2_nateq {F : ℕ} {φ ψ : (Fin F → ℕ) → (Fin F → ℕ) → ℕ} (h : LinF (fun x y => (φ x y : ℤ)))
          (h' : LinF (fun x y => (ψ x y : ℤ))) : Lin2 (fun x y => φ x y = ψ x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle
        simpa only [Nat.cast_inj] using Lin2_eq h h'
      have LinF_natadd {F : ℕ} {φ ψ : (Fin F → ℕ) → (Fin F → ℕ) → ℕ} (h : LinF (fun x y => (φ x y : ℤ)))
          (h' : LinF (fun x y => (ψ x y : ℤ))) : LinF (fun x y => ((φ x y + ψ x y : ℕ) : ℤ)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq
        simpa only [Nat.cast_add] using LinF_add h h'
      have LinF_natconst {F : ℕ} (n : ℕ) : LinF (fun (_ _ : Fin F → ℕ) => (n : ℤ)) := LinF_const _
      have Lin2_ball {F : ℕ} {α : Type} (S : Finset α) {R : α → (Fin F → ℕ) → (Fin F → ℕ) → Prop}
          (h : ∀ a, Lin2 (R a)) : Lin2 (fun x y => ∀ a ∈ S, R a x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_or Lin2_imp Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst
        classical
        induction S using Finset.induction_on with
        | empty => simpa using Lin2_const (F := F) True
        | insert a s _ ih =>
          simpa only [Finset.forall_mem_insert] using Lin2_and (h a) ih
      have Lin2_fixed {F : ℕ} (m : MachineCount) (i : Fin F) :
          Lin2 (fun (x _ : Fin F → ℕ) => ∀ c, m = .fixed c → x i = c) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_le Lin2_eq LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle LinF_natadd Lin2_ball
        by_cases hm : ∃ c, m = .fixed c
        · obtain ⟨c, rfl⟩ := hm
          have : Lin2 (fun (x _ : Fin F → ℕ) => x i = c) := Lin2_nateq (LinF_fst i) (LinF_natconst c)
          have e : (fun (x _ : Fin F → ℕ) => x i = c) =
              (fun (x _ : Fin F → ℕ) => ∀ c', MachineCount.fixed c = .fixed c' → x i = c') := by
            funext x y
            refine propext ⟨fun h c' hc => ?_, fun h => h c rfl⟩
            rw [h]; injection hc
          rw [← e]; exact this
        · have e : (fun (x _ : Fin F → ℕ) => ∀ c, m = .fixed c → x i = c) = fun _ _ => True := by
            funext x y
            exact propext ⟨fun _ => trivial, fun _ c hc => absurd ⟨c, hc⟩ hm⟩
          rw [e]; exact Lin2_const True
      have Lin2_param {F : ℕ} (g : ℕ → Feature) (hg : Function.Injective g) (f : Feature)
          {R : ℕ → (Fin F → ℕ) → (Fin F → ℕ) → Prop} (h : ∀ b, Lin2 (R b)) :
          Lin2 (fun x y => ∀ b, f = g b → R b x y) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed
        by_cases hf : ∃ b, f = g b
        · obtain ⟨b, rfl⟩ := hf
          have e : R b = (fun x y => ∀ b', g b = g b' → R b' x y) := by
            funext x y
            refine propext ⟨fun h b' hb => ?_, fun h => h b rfl⟩
            rw [← hg hb]; exact h
          rw [← e]; exact h b
        · have e : (fun x y => ∀ b, f = g b → R b x y) = fun _ _ => True := by
            funext x y
            exact propext ⟨fun _ => trivial, fun _ b hb => absurd ⟨b, hb⟩ hf⟩
          rw [e]; exact Lin2_const True
      have CSpec_lin : Lin2 (F := 28) CSpec := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_ball Lin2_param
        unfold CSpec
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
      have ASpec_lin : Lin2 (F := 28) (fun x _ => ASpec x) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_ball Lin2_param CSpec_lin
        unfold ASpec
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
      have ZSpec_lin : Lin2 (F := 28) (fun x _ => ZSpec x) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_ball Lin2_param CSpec_lin ASpec_lin
        unfold ZSpec
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
      have R0_lin (l : Prop) : Lin2 (F := 28) (R0 l) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_ball Lin2_param CSpec_lin ASpec_lin ZSpec_lin
        unfold R0
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
      have R1_lin (P : Problem) : Lin2 (F := 28) (R1 P) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master CSpec_lin ASpec_lin ZSpec_lin R0_lin
        unfold R1
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
          | (refine Lin2_ball P.parameters (R := fun f x y => ∀ b, f = Feature.operations b → x 0 = 4 → x 9 ≤ b) fun f => ?_
             refine Lin2_param Feature.operations (fun a b h => by injection h) f fun b => ?_)
          | (refine Lin2_ball P.parameters (R := fun f x y => ∀ b, f = Feature.processing b → x 0 = 7 → 1 ≤ x 21 ∧ x 21 ≤ b) fun f => ?_
             refine Lin2_param Feature.processing (fun a b h => by injection h) f fun b => ?_)
      have R2_lin (P : Problem) : Lin2 (F := 28) (R2 P) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_ball Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin
        unfold R2
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
      have R3_lin (P : Problem) : Lin2 (F := 28) (R3 P) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_le Lin2_eq LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_ball Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin
        unfold R3
        repeat' first
          | with_reducible exact Lin2_const _
          | with_reducible exact LinF_fst _
          | with_reducible exact LinF_snd _
          | with_reducible exact LinF_natconst _
          | with_reducible exact Lin2_fixed _ _
          | with_reducible refine Lin2_and ?_ ?_
          | with_reducible refine Lin2_or ?_ ?_
          | with_reducible refine Lin2_not ?_
          | with_reducible refine Lin2_natle ?_ ?_
          | with_reducible refine Lin2_nateq ?_ ?_
          | with_reducible refine LinF_natadd ?_ ?_
          | with_reducible refine Lin2_imp ?_ ?_
      have RSpec_lin (P : Problem) : Lin2 (F := 28) (RSpec P) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin
        unfold RSpec
        exact Lin2_and (R0_lin _) (Lin2_and (R1_lin P) (Lin2_and (R2_lin P) (R3_lin P)))
      have B2_loop (σ : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop) (H : ℕ → (ℕ × ℕ × ℕ)) (f : ℕ → List (ℕ × ℕ × ℕ)) (n : ℕ)
          (hf : ∀ j < n, (f j ++ [H (j+1)]).IsChain σ ∧ (f j).head? = some (H j)) :
          ∀ rest : List (ℕ × ℕ × ℕ), (H n :: rest).IsChain σ →
          ((List.range n).flatMap f ++ H n :: rest).IsChain σ ∧
            ((List.range n).flatMap f ++ H n :: rest).head? = some (H 0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin
        induction n with
        | zero => intro rest h; simpa using h
        | succ n ih =>
          intro rest h
          obtain ⟨h1, h2⟩ := hf n (Nat.lt_succ_self n)
          obtain ⟨t, ht⟩ : ∃ t, f n = H n :: t := by
            cases hfn : f n with
            | nil => rw [hfn] at h2; simp at h2
            | cons a t => rw [hfn] at h2; simp at h2; exact ⟨t, by rw [h2]⟩
          have h3 : (f n ++ H (n+1) :: rest).IsChain σ := by
            rw [List.isChain_split]
            exact ⟨h1, h⟩
          have h4 := ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) (t ++ H (n+1) :: rest)
            (by rw [ht] at h3; simpa using h3)
          have e : (List.range (n+1)).flatMap f ++ H (n+1) :: rest
              = (List.range n).flatMap f ++ H n :: (t ++ H (n+1) :: rest) := by
            rw [List.range_succ, List.flatMap_append]
            simp [ht]
          rw [e]; exact h4
      have B2_sigma (n : ℕ) (M L : ℕ → ℕ) (σ : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop)
          (hσ : ∀ a b, σ a b ↔ CSpec
            (fun i => if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2 else if i = 5 then n else
              if i = 9 then M a.2.1 else if i = 10 then L a.2.1 else 0)
            (fun i => if i = 0 then b.1 else if i = 1 then b.2.1 else if i = 2 then b.2.2 else 0)) :
          (keys n M L).IsChain σ := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin
        have hM : ∀ j < n, ∀ rest : List (ℕ × ℕ × ℕ), ((5,j,M j) :: rest).IsChain σ → _ := fun j hj =>
          B2_loop σ (fun r => (5,j,r)) (fun r => [(5,j,r),(6,j,r),(7,j,r)]) (M j)
          (fun r hr => by simp [hσ, CSpec]; omega)
        have hC : ∀ j < n, ∀ rest : List (ℕ × ℕ × ℕ), ((9,j,n) :: rest).IsChain σ → _ := fun j hj =>
          B2_loop σ (fun r => (9,j,r)) (fun k => [(9,j,k),(10,j,k)]) n
          (fun r hr => by simp [hσ, CSpec]; omega)
        have hL : ∀ j < n, ∀ rest : List (ℕ × ℕ × ℕ), ((17,j,L j) :: rest).IsChain σ → _ := fun j hj =>
          B2_loop σ (fun r => (17,j,r)) (fun k => [(17,j,k)]) (L j)
          (fun r hr => by simp [hσ, CSpec]; omega)
        have e7 : ∀ j, (List.range (L j)).map (fun t => ((17,j,t) : (ℕ × ℕ × ℕ))) = (List.range (L j)).flatMap (fun t => [(17,j,t)]) := by
          intro j; exact List.map_eq_flatMap
        have c5 := B2_loop σ (fun j => (16,j,0)) (fun j => (16,j,0) ::
            ((List.range (L j)).map (fun t => (17,j,t)) ++ [(17,j,L j)])) n
            (fun j hj => by
              refine ⟨?_, by simp⟩
              have h := hL j hj [(16,j+1,0)] (by simp [hσ, CSpec])
              rw [e7]
              simp only [List.cons_append, List.append_assoc, List.nil_append]
              rw [List.isChain_cons]
              refine ⟨?_, h.1⟩
              rw [h.2]
              simp [hσ, CSpec]; omega) [(18,0,0)] (by simp [hσ, CSpec])
        have c4 := B2_loop σ (fun j => (11,j,0)) (fun j => [(11,j,0),(12,j,0),(13,j,0)]) n
            (fun r hr => by simp [hσ, CSpec]; omega) ((14,0,0) :: (15,0,0) ::
            ((List.range n).flatMap (fun j => (16,j,0) ::
            ((List.range (L j)).map (fun t => (17,j,t)) ++ [(17,j,L j)])) ++ [(16,n,0),(18,0,0)])) (by
              rw [List.isChain_cons, List.isChain_cons, List.isChain_cons]
              refine ⟨by simp [hσ, CSpec], by simp [hσ, CSpec], ?_, c5.1⟩
              rw [c5.2]; simp [hσ, CSpec])
        have c3 := B2_loop σ (fun j => (8,j,0)) (fun j => (8,j,0) ::
            ((List.range n).flatMap (fun k => [(9,j,k),(10,j,k)]) ++ [(9,j,n)])) n
            (fun j hj => by
              refine ⟨?_, by simp⟩
              have h := hC j hj [(8,j+1,0)] (by simp [hσ, CSpec])
              simp only [List.cons_append, List.append_assoc, List.nil_append]
              rw [List.isChain_cons]
              refine ⟨?_, h.1⟩
              rw [h.2]
              simp [hσ, CSpec]; omega) _ (by
              rw [List.isChain_cons]
              refine ⟨?_, c4.1⟩
              rw [c4.2]; simp [hσ, CSpec])
        have c2 := B2_loop σ (fun j => (2,j,0)) (fun j => (2,j,0) :: (3,j,0) :: (4,j,0) ::
            ((List.range (M j)).flatMap (fun r => [(5,j,r),(6,j,r),(7,j,r)]) ++ [(5,j,M j)])) n
            (fun j hj => by
              refine ⟨?_, by simp⟩
              have h := hM j hj [(2,j+1,0)] (by simp [hσ, CSpec])
              simp only [List.cons_append, List.append_assoc, List.nil_append]
              rw [List.isChain_cons, List.isChain_cons, List.isChain_cons]
              refine ⟨?_, ?_, ?_, h.1⟩
              · simp [hσ, CSpec]; omega
              · simp [hσ, CSpec]
              · rw [h.2]
                simp [hσ, CSpec]) _ (by
              rw [List.isChain_cons]
              refine ⟨?_, c3.1⟩
              rw [c3.2]; simp [hσ, CSpec])
        unfold keys
        rw [List.isChain_cons, List.isChain_cons]
        refine ⟨by simp [hσ, CSpec], ?_, c2.1⟩
        rw [c2.2]; simp [hσ, CSpec]
      have B2_transfer (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ)) (n : ℕ) (M L : ℕ → ℕ) (σ : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop)
          (hσ : ∀ a b, σ a b ↔ CSpec
            (fun i => if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2 else if i = 5 then n else
              if i = 9 then M a.2.1 else if i = 10 then L a.2.1 else 0)
            (fun i => if i = 0 then b.1 else if i = 1 then b.2.1 else if i = 2 then b.2.2 else 0)) :
          ∀ l : List (ℕ × ℕ × ℕ), (∀ k ∈ l, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1) →
          l.IsChain σ → (l.map f).IsChain CSpec := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons a t ih =>
          intro h hc
          cases t with
          | nil => simp
          | cons b t =>
            rw [List.isChain_cons_cons] at hc
            rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
            refine ⟨?_, ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) hc.2⟩
            obtain ⟨ha, ha5, ha9, ha10⟩ := h a (by simp)
            obtain ⟨hb, -, -, -⟩ := h b (by simp)
            have hs := (hσ a b).1 hc.1
            have a0 : f a 0 = a.1 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.1) ha
            have a1 : f a 1 = a.2.1 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.2.1) ha
            have a2 : f a 2 = a.2.2 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.2.2) ha
            have b0 : f b 0 = b.1 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.1) hb
            have b1 : f b 1 = b.2.1 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.2.1) hb
            have b2 : f b 2 = b.2.2 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.2.2) hb
            unfold CSpec at hs ⊢
            rw [a0, a1, a2, b0, b1, b2, ha5, ha9, ha10]
            exact hs
      have B2_last (n : ℕ) (M L : ℕ → ℕ) : (keys n M L).getLast? = some (18,0,0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer
        unfold keys
        simp [List.getLast?_cons, List.getLast?_append]
      have keys_chain (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ)) (n : ℕ) (M L : ℕ → ℕ)
          (hf : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1) :
          (((keys n M L).map f).IsChain CSpec) ∧ (∃ a, ((keys n M L).map f).head? = some a ∧ ASpec a) ∧
            (∃ a, ((keys n M L).map f).getLast? = some a ∧ ZSpec a) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop
        obtain ⟨σ, hσ⟩ : ∃ σ : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop, ∀ a b, σ a b ↔ CSpec
            (fun i => if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2 else if i = 5 then n else
              if i = 9 then M a.2.1 else if i = 10 then L a.2.1 else 0)
            (fun i => if i = 0 then b.1 else if i = 1 then b.2.1 else if i = 2 then b.2.2 else 0) :=
          ⟨_, fun _ _ => Iff.rfl⟩
        refine ⟨B2_transfer f n M L σ hσ _ hf (B2_sigma n M L σ hσ), ⟨f (0,0,0), ?_, ?_⟩, ⟨f (18,0,0), ?_, ?_⟩⟩
        · simp [keys]
        · have h := (hf (0,0,0) (by simp [keys])).1
          simpa [keyOf, ASpec] using h
        · rw [List.getLast?_map, B2_last]; rfl
        · have h := (hf (18,0,0) (List.mem_of_getLast? (B2_last n M L))).1
          simpa [keyOf, ZSpec] using h
      have B2_det (n : ℕ) (M L : ℕ → ℕ) (x y x' y' : (Fin 28 → ℕ))
          (hx : x 5 = n ∧ x 9 = M (x 1) ∧ x 10 = L (x 1)) (hy : y 5 = n ∧ y 9 = M (y 1) ∧ y 10 = L (y 1))
          (hk : keyOf x = keyOf y) (h : CSpec x x') (h' : CSpec y y') : keyOf x' = keyOf y' := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain
        simp only [keyOf, Prod.mk.injEq] at hk ⊢
        obtain ⟨h0, h1, h2⟩ := hk
        obtain ⟨hx5, hx9, hx10⟩ := hx
        obtain ⟨hy5, hy9, hy10⟩ := hy
        have e9 : x 9 = y 9 := by rw [hx9, hy9, h1]
        have e10 : x 10 = y 10 := by rw [hx10, hy10, h1]
        have e5 : x 5 = y 5 := by rw [hx5, hy5]
        clear hx9 hy9 hx10 hy10 hx5 hy5
        unfold CSpec at h h'
        rw [← h0, ← h1, ← h2, ← e9, ← e10, ← e5] at h'
        have hlt : x 0 ≤ 17 := by tauto
        generalize x 0 = a at *
        interval_cases a <;> simp at h h' <;> omega
      have B2_unique (n : ℕ) (M L : ℕ → ℕ) : ∀ l1 l2 : List (Fin 28 → ℕ),
          (∀ x ∈ l1, x 5 = n ∧ x 9 = M (x 1) ∧ x 10 = L (x 1)) →
          (∀ x ∈ l2, x 5 = n ∧ x 9 = M (x 1) ∧ x 10 = L (x 1)) →
          l1.IsChain CSpec → l2.IsChain CSpec → (l1.head?.map keyOf = l2.head?.map keyOf) →
          (∀ z ∈ l1.getLast?, z 0 = 18) → (∀ z ∈ l2.getLast?, z 0 = 18) → l1.map keyOf = l2.map keyOf := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain
        have h17 : ∀ x y : (Fin 28 → ℕ), CSpec x y → x 0 ≤ 17 := by
          intro x y h; unfold CSpec at h; tauto
        intro l1
        induction l1 with
        | nil =>
          intro l2 _ _ _ _ hh _ _
          cases l2 with
          | nil => rfl
          | cons b t => simp at hh
        | cons x t1 ih =>
          intro l2 n1 n2 c1 c2 hh z1 z2
          cases l2 with
          | nil => simp at hh
          | cons y t2 =>
            have hk : keyOf x = keyOf y := by simpa using hh
            have hk0 : x 0 = y 0 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.1) hk
            cases t1 with
            | nil =>
              have : x 0 = 18 := z1 x (by simp)
              cases t2 with
              | nil => simp [hk]
              | cons y' t2 =>
                rw [List.isChain_cons_cons] at c2
                have := h17 _ _ c2.1
                omega
            | cons x' t1 =>
              rw [List.isChain_cons_cons] at c1
              cases t2 with
              | nil =>
                have : y 0 = 18 := z2 y (by simp)
                have := h17 _ _ c1.1
                omega
              | cons y' t2 =>
                rw [List.isChain_cons_cons] at c2
                have hk' := B2_det n M L x y x' y' (n1 x (by simp)) (n2 y (by simp)) hk c1.1 c2.1
                have := ih (y' :: t2) (fun a ha => n1 a (List.mem_cons_of_mem _ ha))
                  (fun a ha => n2 a (List.mem_cons_of_mem _ ha)) c1.2 c2.2 (by simpa using hk')
                  (by simpa [List.getLast?_cons_cons] using z1) (by simpa [List.getLast?_cons_cons] using z2)
                rw [List.map_cons, this, hk, ← List.map_cons]
      have chain_keys (recs : List (Fin 28 → ℕ)) (n : ℕ) (M L : ℕ → ℕ) (hN : ∀ x ∈ recs, x 5 = n ∧ x 9 = M (x 1) ∧ x 10 = L (x 1))
          (hA : ∃ a, recs.head? = some a ∧ ASpec a) (hZ : ∃ a, recs.getLast? = some a ∧ ZSpec a)
          (hC : recs.IsChain CSpec) : recs.map keyOf = keys n M L := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last B2_det
        obtain ⟨f, hf⟩ : ∃ f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ), ∀ k, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1 :=
          ⟨fun a i => if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2 else if i = 5 then n else
              if i = 9 then M a.2.1 else if i = 10 then L a.2.1 else 0, fun k => ⟨rfl, rfl, rfl, rfl⟩⟩
        obtain ⟨k1, ⟨a, ha, hA'⟩, ⟨z, hz, hZ'⟩⟩ := keys_chain f n M L (fun k _ => hf k)
        obtain ⟨b, hb, hB'⟩ := hA
        obtain ⟨w, hw, hW'⟩ := hZ
        have key := B2_unique n M L recs ((keys n M L).map f) hN (by
            intro x hx
            obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
            have h1 : f k 1 = k.2.1 := congrArg (fun k : (ℕ × ℕ × ℕ) => k.2.1) (hf k).1
            rw [h1]; exact (hf k).2) hC k1 (by
            rw [ha, hb]
            simp only [Option.map_some, keyOf, hB'.1, hB'.2.1, hB'.2.2, hA'.1, hA'.2.1, hA'.2.2])
            (by rw [hw]; intro u hu; simp at hu; rw [← hu]; exact hW'.1)
            (by rw [hz]; intro u hu; simp at hu; rw [← hu]; exact hZ'.1)
        rw [key, List.map_map]
        have : keyOf ∘ f = id := by funext k; exact (hf k).1
        rw [this, List.map_id]
      have B2_nodup_aux (σ : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop) (ρ : (ℕ × ℕ × ℕ) → ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) (h : ∀ a b, σ a b → ρ a < ρ b)
          (l : List (ℕ × ℕ × ℕ)) (hl : l.IsChain σ) : l.Nodup := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys
        have h1 : (l.map ρ).IsChain (· < ·) := by
          rw [List.isChain_map]; exact hl.imp h
        have h2 : (l.map ρ).Pairwise (· < ·) := List.isChain_iff_pairwise.1 h1
        exact List.Nodup.of_map ρ (h2.imp (fun h => ne_of_lt h))
      have keys_nodup (n : ℕ) (M L : ℕ → ℕ) : (keys n M L).Nodup := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_transfer B2_last keys_chain B2_det B2_unique chain_keys
        obtain ⟨σ, hσ⟩ : ∃ σ : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Prop, ∀ a b, σ a b ↔ CSpec
            (fun i => if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2 else if i = 5 then n else
              if i = 9 then M a.2.1 else if i = 10 then L a.2.1 else 0)
            (fun i => if i = 0 then b.1 else if i = 1 then b.2.1 else if i = 2 then b.2.2 else 0) :=
          ⟨_, fun _ _ => Iff.rfl⟩
        refine B2_nodup_aux σ (fun k => toLex
          ((if k.1 ≤ 1 then k.1 else if k.1 ≤ 7 then 2 else if k.1 ≤ 10 then 3 else if k.1 ≤ 13 then 4 else
            if k.1 ≤ 15 then k.1 else if k.1 ≤ 17 then 16 else 18), toLex (k.2.1, toLex (
            (if k.1 ≤ 5 then k.1 else if k.1 ≤ 7 then 5 else if k.1 ≤ 9 then k.1 else if k.1 ≤ 10 then 9 else k.1),
            toLex (k.2.2, k.1))))) ?_ _ (B2_sigma n M L σ hσ)
        rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩ h
        rw [hσ] at h
        unfold CSpec at h
        simp only [Prod.Lex.toLex_lt_toLex]
        simp at h
        have hlt : a0 ≤ 17 := by tauto
        clear hσ
        interval_cases a0 <;> simp at h
        all_goals first
          | (obtain ⟨rfl, rfl, rfl⟩ := h; simp; done)
          | ((rcases Nat.lt_or_ge a1 n with q | q) <;> [have h3 := h.1 q; have h3 := h.2 q] <;>
              (obtain ⟨rfl, rfl, rfl⟩ := h3; simp); done)
          | ((rcases Nat.lt_or_ge a2 n with q | q) <;> [have h3 := h.1 q; have h3 := h.2 q] <;>
              (obtain ⟨rfl, rfl, rfl⟩ := h3; simp); done)
          | ((rcases Nat.lt_or_ge a2 (M a1) with q | q) <;> [have h3 := h.1 q; have h3 := h.2 q] <;>
              (obtain ⟨rfl, rfl, rfl⟩ := h3; simp); done)
          | ((rcases Nat.lt_or_ge a2 (L a1) with q | q) <;> [have h3 := h.1 q; have h3 := h.2 q] <;>
              (obtain ⟨rfl, rfl, rfl⟩ := h3; simp); done)
      have b3_flt {α β γ : Type} (p : β → Bool) (v : β → γ) (f : α → List β) (l : List α) :
          ((l.flatMap f).filter p).map v = l.flatMap (fun j => ((f j).filter p).map v) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup
        induction l with
        | nil => rfl
        | cons a l ih => simp only [List.flatMap_cons, List.filter_append, List.map_append, ih]
      have b3_congr {γ : Type} (n : ℕ) (f g : ℕ → List γ) (h : ∀ j < n, f j = g j) :
          (List.range n).flatMap f = (List.range n).flatMap g := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt
        have h' : ∀ l : List ℕ, (∀ j ∈ l, j < n) → l.flatMap f = l.flatMap g := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a l ih =>
            intro hl
            rw [List.flatMap_cons, List.flatMap_cons, h a (hl a (by simp)), ih (fun j hj => hl j (by simp [hj]))]
        exact h' _ (fun j hj => List.mem_range.1 hj)
      have b3_ofFn {γ : Type} (n : ℕ) (g : Fin n → List γ) (g' : ℕ → List γ) (h : ∀ j : Fin n, g j = g' j.val) :
          (List.range n).flatMap g' = (List.ofFn g).flatten := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr
        rw [← List.map_coe_finRange_eq_range, List.flatMap_map, List.ofFn_eq_map, List.flatMap_def]
        congr 1
        apply List.map_congr_left
        intro j _
        exact (h j).symm
      have b3_len {γ : Type} (n c : ℕ) (f : ℕ → List γ) (h : ∀ j < n, (f j).length ≤ c) :
          ((List.range n).flatMap f).length ≤ n * c := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn
        have h' : ∀ l : List ℕ, (∀ j ∈ l, j < n) → (l.flatMap f).length ≤ l.length * c := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a l ih =>
            intro hl
            have h1 := h a (hl a (by simp))
            have h2 := ih (fun j hj => hl j (by simp [hj]))
            rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            omega
        have := h' (List.range n) (fun j hj => List.mem_range.1 hj)
        simpa using this
      have mem_keys (n : ℕ) (M L : ℕ → ℕ) (K J T : ℕ) : (K, J, T) ∈ keys n M L ↔
          (K = 0 ∧ J = 0 ∧ T = 0) ∨ (K = 1 ∧ J = 0 ∧ T = 0) ∨ (K = 2 ∧ J ≤ n ∧ T = 0) ∨ (K = 3 ∧ J < n ∧ T = 0) ∨
          (K = 4 ∧ J < n ∧ T = 0) ∨ (K = 5 ∧ J < n ∧ T ≤ M J) ∨ (K = 6 ∧ J < n ∧ T < M J) ∨ (K = 7 ∧ J < n ∧ T < M J) ∨
          (K = 8 ∧ J ≤ n ∧ T = 0) ∨ (K = 9 ∧ J < n ∧ T ≤ n) ∨ (K = 10 ∧ J < n ∧ T < n) ∨ (K = 11 ∧ J ≤ n ∧ T = 0) ∨
          (K = 12 ∧ J < n ∧ T = 0) ∨ (K = 13 ∧ J < n ∧ T = 0) ∨ (K = 14 ∧ J = 0 ∧ T = 0) ∨ (K = 15 ∧ J = 0 ∧ T = 0) ∨
          (K = 16 ∧ J ≤ n ∧ T = 0) ∨ (K = 17 ∧ J < n ∧ T ≤ L J) ∨ (K = 18 ∧ J = 0 ∧ T = 0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len
        simp only [keys, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
          List.not_mem_nil, or_false]
        constructor
        · rintro (h | h | ⟨j, hj, h | h | h | ⟨r, hr, h | h | h⟩ | h⟩ | h | ⟨j, hj, h | ⟨r, hr, h | h⟩ | h⟩ | h |
            ⟨j, hj, h | h | h⟩ | h | h | h | ⟨j, hj, h | ⟨r, hr, h⟩ | h⟩ | h | h) <;>
          (obtain ⟨h1, h2, h3⟩ := h; subst h1; subst h2; subst h3; simp <;> omega)
        · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h) <;>
          (obtain ⟨h1, h2, h3⟩ := h; subst h1; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat,
            OfNat.one_ne_ofNat, Nat.reduceEqDiff, zero_ne_one, one_ne_zero, false_and, true_and, and_false, or_false, false_or,
            exists_false]
           first
            | exact ⟨h2, h3⟩
            | exact ⟨J, h2, rfl, h3⟩
            | exact ⟨J, h2, T, h3, rfl, rfl⟩
            | exact (Nat.lt_or_eq_of_le h2).elim (fun h => Or.inl ⟨J, h, rfl, h3⟩) (fun h => Or.inr ⟨h, h3⟩)
            | exact ⟨J, h2, (Nat.lt_or_eq_of_le h3).elim (fun h => Or.inl ⟨T, h, rfl, rfl⟩) (fun h => Or.inr ⟨rfl, h⟩)⟩)
      have keys_nums {n m : ℕ} (P : Problem) (I : Instance n m) (y : Bound P.criterion) (Ys Ya : ℕ) (M L Rel Wt D : ℕ → ℕ)
          (Mch Pr X : ℕ → ℕ → ℕ) (hl : Link P I y Ys Ya M Rel Wt D Mch Pr X) (v : (ℕ × ℕ × ℕ) → ℕ)
          (h0 : v (0,0,0) = n) (h1 : v (1,0,0) = m) (h3 : ∀ j < n, v (3,j,0) = Rel j) (h4 : ∀ j < n, v (4,j,0) = M j)
          (h6 : ∀ j < n, ∀ r < M j, v (6,j,r) = Mch j r) (h7 : ∀ j < n, ∀ r < M j, v (7,j,r) = Pr j r)
          (h10 : ∀ j < n, ∀ k < n, v (10,j,k) = X j k) (h12 : ∀ j < n, v (12,j,0) = Wt j) (h13 : ∀ j < n, v (13,j,0) = D j)
          (h14 : v (14,0,0) = Ys) (h15 : v (15,0,0) = Ya) :
          ((keys n M L).filter (gKey (decide (P.criterion = .lmax)))).map v = instanceNumbers I P.criterion y := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_congr b3_len mem_keys
        obtain ⟨hj, hop, hpr, -, hth⟩ := hl
        have g0 : ∀ j r, gKey (decide (P.criterion = .lmax)) (0,j,r) = true := by intro j r; simp [gKey]
        have g1 : ∀ j r, gKey (decide (P.criterion = .lmax)) (1,j,r) = true := by intro j r; simp [gKey]
        have g2 : ∀ j r, gKey (decide (P.criterion = .lmax)) (2,j,r) = false := by intro j r; simp [gKey]
        have g3 : ∀ j r, gKey (decide (P.criterion = .lmax)) (3,j,r) = true := by intro j r; simp [gKey]
        have g4 : ∀ j r, gKey (decide (P.criterion = .lmax)) (4,j,r) = true := by intro j r; simp [gKey]
        have g5 : ∀ j r, gKey (decide (P.criterion = .lmax)) (5,j,r) = false := by intro j r; simp [gKey]
        have g6 : ∀ j r, gKey (decide (P.criterion = .lmax)) (6,j,r) = true := by intro j r; simp [gKey]
        have g7 : ∀ j r, gKey (decide (P.criterion = .lmax)) (7,j,r) = true := by intro j r; simp [gKey]
        have g8 : ∀ j r, gKey (decide (P.criterion = .lmax)) (8,j,r) = false := by intro j r; simp [gKey]
        have g9 : ∀ j r, gKey (decide (P.criterion = .lmax)) (9,j,r) = false := by intro j r; simp [gKey]
        have g10 : ∀ j r, gKey (decide (P.criterion = .lmax)) (10,j,r) = true := by intro j r; simp [gKey]
        have g11 : ∀ j r, gKey (decide (P.criterion = .lmax)) (11,j,r) = false := by intro j r; simp [gKey]
        have g12 : ∀ j r, gKey (decide (P.criterion = .lmax)) (12,j,r) = true := by intro j r; simp [gKey]
        have g13 : ∀ j r, gKey (decide (P.criterion = .lmax)) (13,j,r) = true := by intro j r; simp [gKey]
        have g14 : ∀ j r, gKey (decide (P.criterion = .lmax)) (14,j,r) = decide (P.criterion = .lmax) := by intro j r; simp [gKey]
        have g15 : ∀ j r, gKey (decide (P.criterion = .lmax)) (15,j,r) = true := by intro j r; simp [gKey]
        have g16 : ∀ j r, gKey (decide (P.criterion = .lmax)) (16,j,r) = false := by intro j r; simp [gKey]
        have g18 : ∀ j r, gKey (decide (P.criterion = .lmax)) (18,j,r) = false := by intro j r; simp [gKey]
        have k1 : (List.range n).flatMap (fun j => v (3,j,0) :: v (4,j,0) :: (List.range (M j)).flatMap (fun r => [v (6,j,r), v (7,j,r)])) =
            (List.ofFn fun j : Fin n =>
            [I.shop.release j, (I.shop.ops j).length] ++ ((I.shop.ops j).map fun e => [e.1.val, e.2]).flatten).flatten := by
          apply b3_ofFn
          intro j
          obtain ⟨a1, a2, -, -⟩ := hj j
          rw [h3 j j.2, h4 j j.2, a2, List.cons_append, List.cons_append, List.nil_append, a1]
          congr 2
          have : (I.shop.ops j).map (fun e => [e.1.val, e.2]) =
              List.ofFn (fun r : Fin (I.shop.ops j).length => [((I.shop.ops j)[r]).1.val, ((I.shop.ops j)[r]).2]) := by
            apply List.ext_getElem
            · simp
            · intro i hi hi'; simp
          rw [this]
          symm
          apply b3_ofFn
          intro r
          obtain ⟨b1, b2⟩ := hop j r.1 r.2
          rw [h6 j j.2 r.1 (by rw [a1]; exact r.2), h7 j j.2 r.1 (by rw [a1]; exact r.2), b1, b2]
          rfl
        have k2 : (List.range n).flatMap (fun j => (List.range n).flatMap (fun k => [v (10,j,k)])) =
            (List.ofFn fun j : Fin n => List.ofFn fun k : Fin n => if (j, k) ∈ I.shop.prec then 1 else 0).flatten := by
          apply b3_ofFn
          intro j
          have : (List.ofFn fun k : Fin n => if (j, k) ∈ I.shop.prec then 1 else 0) =
              (List.ofFn fun k : Fin n => [if (j, k) ∈ I.shop.prec then 1 else 0]).flatten := by
            rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.flatMap_def]
            induction List.finRange n with
            | nil => rfl
            | cons a l ih => rw [List.map_cons, List.flatMap_cons, ih]; rfl
          rw [this]
          symm
          apply b3_ofFn
          intro k
          rw [h10 j j.2 k k.2]
          by_cases hjk : (j, k) ∈ I.shop.prec
          · rw [if_pos hjk, (hpr j k).1 hjk]
          · rw [if_neg hjk, (hpr j k).2 hjk]
        have k3 : (List.range n).flatMap (fun j => [v (12,j,0), v (13,j,0)]) =
            (List.ofFn fun j : Fin n => [I.weight j, I.due j]).flatten := by
          apply b3_ofFn
          intro j
          obtain ⟨-, -, a3, a4⟩ := hj j
          rw [h12 j j.2, h13 j j.2, a3, a4]
        rw [instanceNumbers, hth, SchedComplexity.Shops.ShopInstance.code, List.dropLast_concat, ← k1, ← k2, ← k3]
        simp only [keys, List.filter_cons, List.filter_append, List.filter_nil, List.map_append, List.map_cons, List.map_nil, b3_flt,
          g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g18, h0, h1, if_true,
          Bool.false_eq_true, if_false, List.append_nil]
        by_cases hc : P.criterion = .lmax <;> simp [hc, h14, h15] <;>
        · intro a a1 b x _ h
          rcases h with ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩ | ⟨rfl, _, _⟩ <;> simp [gKey]
      have keys_length (n : ℕ) (M L : ℕ → ℕ) (b : ℕ) (hn : n ≤ b) (hM : ∀ j < n, M j ≤ b) (hL : ∀ j < n, L j ≤ b) :
          (keys n M L).length ≤ 20 * (b + 1) ^ 2 + 20 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn mem_keys keys_nums
        have e1 := b3_len n (3 * b + 4) (fun j => ((2,j,0) :: (3,j,0) :: (4,j,0) ::
            ((List.range (M j)).flatMap (fun r => [(5,j,r),(6,j,r),(7,j,r)]) ++ [(5,j,M j)]) : List (ℕ × ℕ × ℕ))) (by
          intro j hj
          have := hM j hj
          have h2 := b3_len (M j) 3 (fun r => ([(5,j,r),(6,j,r),(7,j,r)] : List (ℕ × ℕ × ℕ))) (by intro r _; simp)
          simp only [List.length_cons, List.length_append, List.length_nil] at h2 ⊢
          omega)
        have e2 := b3_len n (2 * b + 2) (fun j => ((8,j,0) ::
            ((List.range n).flatMap (fun k => [(9,j,k),(10,j,k)]) ++ [(9,j,n)]) : List (ℕ × ℕ × ℕ))) (by
          intro j hj
          have h2 := b3_len n 2 (fun k => ([(9,j,k),(10,j,k)] : List (ℕ × ℕ × ℕ))) (by intro r _; simp)
          simp only [List.length_cons, List.length_append, List.length_nil] at h2 ⊢
          omega)
        have e3 := b3_len n 3 (fun j => ([(11,j,0),(12,j,0),(13,j,0)] : List (ℕ × ℕ × ℕ))) (by intro r _; simp)
        have e4 := b3_len n (b + 2) (fun j => ((16,j,0) ::
            ((List.range (L j)).map (fun t => (17,j,t)) ++ [(17,j,L j)]) : List (ℕ × ℕ × ℕ))) (by
          intro j hj
          have := hL j hj
          simp only [List.length_cons, List.length_append, List.length_nil, List.length_map, List.length_range]
          omega)
        have f1 := Nat.mul_le_mul_right (3 * b + 4) hn
        have f2 := Nat.mul_le_mul_right (2 * b + 2) hn
        have f3 := Nat.mul_le_mul_right 3 hn
        have f4 := Nat.mul_le_mul_right (b + 2) hn
        simp only [keys, List.length_cons, List.length_append, List.length_nil]
        nlinarith [e1, e2, e3, e4, f1, f2, f3, f4]
      have K1_proj (lm : Bool) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ) (K J T : ℕ) (x : (Fin 28 → ℕ)) (hx : x = fOf lm n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K, J, T)) :
        (x 0 = K) ∧ (x 1 = J) ∧ (x 2 = T) ∧ (x 5 = n) ∧ (x 6 = m) ∧ (x 7 = Ys) ∧ (x 8 = Ya) ∧ (x 9 = M J) ∧ (x 10 = L J) ∧ (x 11 = Rel J) ∧ (x 12 = Wt J) ∧ (x 13 = D J) ∧ (x 14 = B J) ∧ (x 15 = Cc J) ∧ (x 16 = Rank J) ∧ (x 17 = Pos J) ∧ (x 18 = Asg J) ∧ (x 19 = VV J) ∧ (x 20 = Mch J T) ∧ (x 21 = Pr J T) ∧ (x 22 = St J T) ∧ (x 23 = ∑ r ∈ Finset.range T, Pr J r) ∧ (x 24 = Wt J / 2 ^ T) ∧ (x 25 = VV J * 2 ^ T) ∧ (x 26 = (∑ j ∈ Finset.range J, Wt j * VV j) + (Wt J % 2 ^ T) * VV J) ∧ (x 27 = Gt) ∧
        ((K = 0 → x 3 = n) ∧ (K = 1 → x 3 = m) ∧ (K = 3 → x 3 = Rel J) ∧ (K = 4 → x 3 = M J) ∧ (K = 6 → x 3 = Mch J T) ∧ (K = 7 → x 3 = Pr J T) ∧ (K = 10 → x 3 = X J T) ∧ (K = 12 → x 3 = Wt J) ∧ (K = 13 → x 3 = D J) ∧ (K = 14 → x 3 = Ys) ∧ (K = 15 → x 3 = Ya)) ∧
        ((K = 0 ∨ K = 1 ∨ K = 3 ∨ K = 4 ∨ K = 6 ∨ K = 7 ∨ K = 10 ∨ K = 12 ∨ K = 13 ∨ K = 15 ∨
          (K = 14 ∧ lm = true)) → x 4 = 1) ∧
        ((K = 2 ∨ K = 5 ∨ K = 8 ∨ K = 9 ∨ K = 11 ∨ K = 16 ∨ K = 17 ∨ K = 18 ∨ (K = 14 ∧ ¬ lm = true)) → x 4 = 0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length
        subst hx
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · rintro rfl; rfl
        · intro h
          change (if gKey lm (K, J, T) then 1 else 0) = 1
          rw [if_pos]
          exact decide_eq_true h
        · intro h
          change (if gKey lm (K, J, T) then 1 else 0) = 0
          rw [if_neg]
          intro h'
          have h'' := of_decide_eq_true h'
          dsimp only at h''
          rcases h with h | h | h | h | h | h | h | h | ⟨h, h2⟩
          all_goals first
            | (subst h; simp at h''; done)
            | (subst h; simp at h''; exact h2 h'')
      have K1_mem (n : ℕ) (M L : ℕ → ℕ) (K J T : ℕ) (hk : (K, J, T) ∈ keys n M L) :
          (K = 2 → J ≤ n ∧ T = 0) ∧ (K = 3 → J < n ∧ T = 0) ∧ (K = 4 → J < n ∧ T = 0) ∧ (K = 5 → J < n ∧ T ≤ M J) ∧
          (K = 6 → J < n ∧ T < M J) ∧ (K = 7 → J < n ∧ T < M J) ∧ (K = 10 → J < n ∧ T < n) ∧ (K = 12 → J < n ∧ T = 0) ∧
          (K = 16 → J ≤ n ∧ T = 0) ∧ (K = 17 → J < n ∧ T ≤ L J) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len keys_nums keys_length K1_proj
        have h := (mem_keys n M L K J T).1 hk
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hK <;> omega
      have K1_trace (W v S T : ℕ) : 
          ((W / 2 ^ T = W / 2 ^ (T+1) + W / 2 ^ (T+1) ∧ S + W % 2 ^ (T+1) * v = S + W % 2 ^ T * v) ∨
           (W / 2 ^ T = W / 2 ^ (T+1) + W / 2 ^ (T+1) + 1 ∧ S + W % 2 ^ (T+1) * v = S + W % 2 ^ T * v + v * 2 ^ T)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem
        have h1 : W / 2 ^ (T+1) = W / 2 ^ T / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
        have h2 : W % 2 ^ (T+1) = W % 2 ^ T + 2 ^ T * (W / 2 ^ T % 2) := by rw [pow_succ, Nat.mod_mul]
        rw [h1, h2]
        rcases Nat.mod_two_eq_zero_or_one (W / 2 ^ T) with h | h
        · left; rw [h]; refine ⟨by omega, by simp⟩
        · right; rw [h]; refine ⟨by omega, by ring⟩
      have K1_R0 (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) (K J T K' J' T' : ℕ) (ha : (K, J, T) ∈ keys n M L) (hb : (K', J', T') ∈ keys n M L) (x y : (Fin 28 → ℕ))
          (hx : x = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K, J, T)) (hy : y = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K', J', T')) : R0 (P.criterion = .lmax) x y := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_trace
        obtain ⟨a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, ⟨a3_0, a3_1, a3_3, a3_4, a3_6, a3_7, a3_10, a3_12, a3_13, a3_14, a3_15⟩, a41, a40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K J T x hx
        obtain ⟨b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, ⟨b3_0, b3_1, b3_3, b3_4, b3_6, b3_7, b3_10, b3_12, b3_13, b3_14, b3_15⟩, b41, b40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K' J' T' y hy
        obtain ⟨am2, am3, am4, am5, am6, am7, am10, am12, am16, am17⟩ := K1_mem n M L K J T ha
        obtain ⟨bm2, bm3, bm4, bm5, bm6, bm7, bm10, bm12, bm16, bm17⟩ := K1_mem n M L K' J' T' hb
        obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩,
          ⟨c1, c2, c3, c4, c5, c6, c7⟩, hL⟩ := h
        clear hx hy ha hb
        unfold R0
        simp only [a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27]
        refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_, a3_0, a3_1, a3_3, a3_4, a3_6, a3_7, ?_, a3_12, a3_13, a3_14, a3_15,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro rfl; simp
        · rintro _ _ _ _ rfl rfl; simp
        · intro hK; rw [a3_10 hK]; exact i9 _ (am10 hK).1 _ (am10 hK).2
        · intro hK hK' e1 e2; rw [a3_10 hK, b3_10 hK', e1, e2]
        · intro hc; apply a41; simpa using hc
        · intro hc; apply a40; simpa using hc
        · rintro _ rfl; simp
        · rintro _ _ rfl rfl; rw [Finset.sum_range_succ]
        · rintro _ _ rfl rfl; rfl
      have K1_R1 (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) (K J T K' J' T' : ℕ) (ha : (K, J, T) ∈ keys n M L) (hb : (K', J', T') ∈ keys n M L) (x y : (Fin 28 → ℕ))
          (hx : x = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K, J, T)) (hy : y = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K', J', T')) : R1 P x y := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_trace K1_R0
        obtain ⟨a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, ⟨a3_0, a3_1, a3_3, a3_4, a3_6, a3_7, a3_10, a3_12, a3_13, a3_14, a3_15⟩, a41, a40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K J T x hx
        obtain ⟨b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, ⟨b3_0, b3_1, b3_3, b3_4, b3_6, b3_7, b3_10, b3_12, b3_13, b3_14, b3_15⟩, b41, b40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K' J' T' y hy
        obtain ⟨am2, am3, am4, am5, am6, am7, am10, am12, am16, am17⟩ := K1_mem n M L K J T ha
        obtain ⟨bm2, bm3, bm4, bm5, bm6, bm7, bm10, bm12, bm16, bm17⟩ := K1_mem n M L K' J' T' hb
        obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩,
          ⟨c1, c2, c3, c4, c5, c6, c7⟩, hL⟩ := h
        clear hx hy ha hb
        unfold R1
        simp only [a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27]
        refine ⟨i1, i2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hK; exact i3 _ (am6 hK).1 _ (am6 hK).2
        · intro h1 hK; exact i4 h1 _ (am4 hK).1
        · intro h1 h2
          exact ⟨fun hK => (i5 h1 h2 _ (am4 hK).1).1, fun hK => (i5 h1 h2 _ (am6 hK).1).2 _ (am6 hK).2⟩
        · intro h1 h2
          exact ⟨fun hK => (i6 h1 h2 _ (am4 hK).1).1, fun hK => (i6 h1 h2 _ (am6 hK).1).2 _ (am6 hK).2⟩
        · intro h1 h2 hK hj; exact i7 h1 h2 _ (by omega)
        · intro h1 h2 hK; exact i8 h1 h2 _ (am3 hK).1
        · intro hK h3 hK' e
          rw [a3_10 hK] at h3
          rw [e]
          exact i10 _ (am10 hK).1 _ (am10 hK).2 h3
        · intro h1 h2 hK hK' h3 h4
          rw [a3_10 hK] at h3
          rw [b3_10 hK'] at h4
          refine ⟨fun hg e => ?_, fun hg e => ?_⟩
          · subst e; exact (i11 h1 h2).1 hg _ (am10 hK).1 _ (bm10 hK').1 _ (am10 hK).2 h3 h4
          · subst e; exact (i11 h1 h2).2 hg _ (am10 hK).1 _ (am10 hK).2 _ (bm10 hK').2 h3 h4
        · intro h1 h2 hK; rw [a3_10 hK]; exact i12 h1 h2 _ (am10 hK).1 _ (am10 hK).2
        · intro f hf b hb hK; subst hb; exact i13 b hf _ (am4 hK).1
        · intro f hf b hb hK; subst hb; exact i14 b hf _ (am7 hK).1 _ (am7 hK).2
        · intro h1 hK; exact i15 h1 _ (am12 hK).1
      have K1_R2 (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) (K J T K' J' T' : ℕ) (ha : (K, J, T) ∈ keys n M L) (hb : (K', J', T') ∈ keys n M L) (x y : (Fin 28 → ℕ))
          (hx : x = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K, J, T)) (hy : y = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K', J', T')) : R2 P x y := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_trace K1_R0 K1_R1
        obtain ⟨a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, ⟨a3_0, a3_1, a3_3, a3_4, a3_6, a3_7, a3_10, a3_12, a3_13, a3_14, a3_15⟩, a41, a40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K J T x hx
        obtain ⟨b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, ⟨b3_0, b3_1, b3_3, b3_4, b3_6, b3_7, b3_10, b3_12, b3_13, b3_14, b3_15⟩, b41, b40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K' J' T' y hy
        obtain ⟨am2, am3, am4, am5, am6, am7, am10, am12, am16, am17⟩ := K1_mem n M L K J T ha
        obtain ⟨bm2, bm3, bm4, bm5, bm6, bm7, bm10, bm12, bm16, bm17⟩ := K1_mem n M L K' J' T' hb
        obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩,
          ⟨c1, c2, c3, c4, c5, c6, c7⟩, hL⟩ := h
        clear hx hy ha hb
        unfold R2
        simp only [a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hK; exact s1 _ (am7 hK).1 _ (am7 hK).2
        · rintro hK hK' rfl rfl; exact s2 _ (am7 hK).1 _ (bm7 hK').2
        · intro h1 hK hj; exact s3 h1 _ hj
        · intro h1 hK hK' hne e; exact s4 h1 _ (am7 hK).1 _ (am7 hK).2 _ (bm7 hK').1 _ (bm7 hK').2 hne e
        · intro h1 hK hK' hne e; exact s5 h1 _ (am7 hK).1 _ (am7 hK).2 _ (bm7 hK').1 _ (bm7 hK').2 hne e
        · rintro hK h3 hK' rfl
          rw [a3_10 hK] at h3
          exact s6 _ (am10 hK).1 _ (am10 hK).2 h3 _ (bm7 hK').2
        · intro hK; exact s7 _ (am7 hK).1 _ (am7 hK).2
        · rintro hK rfl; exact s8 _ (am7 hK).1 (am7 hK).2
        · rintro h1 hK rfl h2; exact s9 h1 _ (am5 hK).1 h2
        · intro h1 hK hK' hj hj' e; exact s10 h1 _ hj _ hj' e
        · intro h1 hK hK' hlt e; exact s11 h1 _ (am7 hK).1 _ (am7 hK).2 _ (bm7 hK').1 _ (bm7 hK').2 hlt e
        · intro h1 hK hj; exact s12 h1 _ hj
      have K1_R3 (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) (K J T K' J' T' : ℕ) (ha : (K, J, T) ∈ keys n M L) (hb : (K', J', T') ∈ keys n M L) (x y : (Fin 28 → ℕ))
          (hx : x = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K, J, T)) (hy : y = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X (K', J', T')) : R3 P x y := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_R0 K1_R1 K1_R2
        obtain ⟨a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, ⟨a3_0, a3_1, a3_3, a3_4, a3_6, a3_7, a3_10, a3_12, a3_13, a3_14, a3_15⟩, a41, a40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K J T x hx
        obtain ⟨b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, ⟨b3_0, b3_1, b3_3, b3_4, b3_6, b3_7, b3_10, b3_12, b3_13, b3_14, b3_15⟩, b41, b40⟩ := K1_proj _ n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X K' J' T' y hy
        obtain ⟨am2, am3, am4, am5, am6, am7, am10, am12, am16, am17⟩ := K1_mem n M L K J T ha
        obtain ⟨bm2, bm3, bm4, bm5, bm6, bm7, bm10, bm12, bm16, bm17⟩ := K1_mem n M L K' J' T' hb
        obtain ⟨⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15⟩, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩,
          ⟨c1, c2, c3, c4, c5, c6, c7⟩, hL⟩ := h
        clear hx hy ha hb
        unfold R3
        simp only [a0, a1, a2, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, b0, b1, b2, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27]
        refine ⟨?_, c2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro h1 hK hj; exact c1 h1 _ hj
        · intro h1 hK hj; exact c3 h1 _ hj
        · intro h1 hK hj; exact c4 h1 _ hj
        · intro h1 hK hj; exact c5 h1 _ hj
        · intro h1 hK hj; exact c6 h1 _ hj
        · rintro h1 hK rfl
          have hT := (am16 hK).2
          subst hT
          simpa [Nat.mod_one] using c7 h1
        · rintro hK rfl
          have hT := (am16 hK).2
          subst hT
          simp [Nat.mod_one]
        · rintro hK hK' rfl rfl
          have hT := (am16 hK).2
          subst hT
          simp
        · rintro hK hK' rfl rfl
          exact ⟨by rw [pow_succ]; ring, K1_trace _ _ _ _⟩
        · rintro hK rfl
          exact Nat.div_eq_of_lt (hL _)
        · rintro hK rfl hK' rfl
          have hT := (bm16 hK').2
          subst hT
          rw [Nat.mod_eq_of_lt (hL _), Finset.sum_range_succ]
          simp [Nat.mod_one]
      have complete_R (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) :
          ∀ a ∈ keys n M L, ∀ b ∈ keys n M L,
            RSpec P (fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X a)
              (fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X b) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace
        rintro ⟨K, J, T⟩ ha ⟨K', J', T'⟩ hb
        exact ⟨K1_R0 P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X h K J T K' J' T' ha hb _ _ rfl rfl,
          K1_R1 P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X h K J T K' J' T' ha hb _ _ rfl rfl,
          K1_R2 P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X h K J T K' J' T' ha hb _ _ rfl rfl,
          K1_R3 P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X h K J T K' J' T' ha hb _ _ rfl rfl⟩
      have k2_ext {n : ℕ} (f : Fin n → ℕ) : ∃ g : ℕ → ℕ, (∀ j : Fin n, g j = f j) ∧
          ∀ K, (∀ j, f j ≤ K) → ∀ j, g j ≤ K := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R
        refine ⟨fun j => if h : j < n then f ⟨j, h⟩ else 0, fun j => by simp, fun K hK j => ?_⟩
        by_cases h : j < n
        · simpa [h] using hK ⟨j, h⟩
        · simp [h]
      have k2_ext2 {n : ℕ} (len : Fin n → ℕ) (f : (j : Fin n) → Fin (len j) → ℕ) :
          ∃ g : ℕ → ℕ → ℕ, (∀ (j : Fin n) (r : Fin (len j)), g j r = f j r) ∧
          ∀ K, (∀ j r, f j r ≤ K) → ∀ j r, g j r ≤ K := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext
        refine ⟨fun j r => if h : j < n then (if h' : r < len ⟨j, h⟩ then f ⟨j, h⟩ ⟨r, h'⟩ else 0) else 0,
          fun j r => by simp, fun K hK j r => ?_⟩
        by_cases h : j < n
        · by_cases h' : r < len ⟨j, h⟩
          · simpa [h, h'] using hK ⟨j, h⟩ ⟨r, h'⟩
          · simp [h, h']
        · simp [h]
      have k2_rank {n : ℕ} (p : Finset (Fin n × Fin n))
          (hac : ∀ j : Fin n, ¬ Relation.TransGen (fun a b => (a, b) ∈ p) j j) :
          ∃ Rank : Fin n → ℕ, (∀ j k, (j, k) ∈ p → Rank j < Rank k) ∧ ∀ j, Rank j ≤ n := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2
        classical
        refine ⟨fun j => (Finset.univ.filter (fun i => Relation.TransGen (fun a b => (a, b) ∈ p) i j)).card,
          fun j k hjk => ?_, fun j => ?_⟩
        · apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨j, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Relation.TransGen.single hjk
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact hac j
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact Relation.TransGen.tail hi hjk
        · exact (Finset.card_le_univ _).trans (by simp)
      have k2_prec {n m : ℕ} (lam : Parameters) (I : Instance n m) (hd : DataRestrictions lam I)
          (X : ℕ → ℕ → ℕ) (hX : ∀ j k : Fin n, X j k = if (j, k) ∈ I.shop.prec then 1 else 0) :
          (∀ j : Fin n, ¬ Relation.TransGen (fun a b => (a, b) ∈ I.shop.prec) j j) ∧
          ∃ Gt ≤ 1, (Feature.precedence ∉ lam → Feature.tree ∈ lam →
            (Gt = 0 → ∀ j < n, ∀ j' < n, ∀ k < n, X j k = 1 → X j' k = 1 → j = j') ∧
            (1 ≤ Gt → ∀ j < n, ∀ k < n, ∀ k' < n, X j k = 1 → X j k' = 1 → k = k')) ∧
          (Feature.precedence ∉ lam → Feature.tree ∉ lam → ∀ j < n, ∀ k < n, X j k = 0) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank
        have hX1 : ∀ j k : Fin n, X j k = 1 → (j, k) ∈ I.shop.prec := by
          intro j k h
          rw [hX] at h
          by_contra hc
          simp [hc] at h
        obtain ⟨-, hp, -⟩ := hd
        by_cases h1 : Feature.precedence ∈ lam
        · rw [if_pos h1] at hp
          exact ⟨hp, 0, by omega, fun h => absurd h1 h, fun h => absurd h1 h⟩
        · rw [if_neg h1] at hp
          by_cases h2 : Feature.tree ∈ lam
          · rw [if_pos h2] at hp
            refine ⟨hp.1, ?_⟩
            rcases hp.2 with h | h
            · refine ⟨0, by omega, fun _ _ => ⟨fun _ j hj j' hj' k hk e e' => ?_, fun h => by omega⟩,
                fun _ h => absurd h2 h⟩
              have a1 := hX1 ⟨j, hj⟩ ⟨k, hk⟩ e
              have a2 := hX1 ⟨j', hj'⟩ ⟨k, hk⟩ e'
              have := Finset.card_le_one.1 (h ⟨k, hk⟩) _ (Finset.mem_filter.2 ⟨a1, rfl⟩) _
                (Finset.mem_filter.2 ⟨a2, rfl⟩)
              simpa using this
            · refine ⟨1, by omega, fun _ _ => ⟨fun h => by omega, fun _ j hj k hk k' hk' e e' => ?_⟩,
                fun _ h => absurd h2 h⟩
              have a1 := hX1 ⟨j, hj⟩ ⟨k, hk⟩ e
              have a2 := hX1 ⟨j, hj⟩ ⟨k', hk'⟩ e'
              have := Finset.card_le_one.1 (h ⟨j, hj⟩) _ (Finset.mem_filter.2 ⟨a1, rfl⟩) _
                (Finset.mem_filter.2 ⟨a2, rfl⟩)
              simpa using this
          · rw [if_neg h2] at hp
            refine ⟨fun j h => ?_, 0, by omega, fun _ h => absurd h h2, fun _ _ j hj k hk => ?_⟩
            · obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 h
              simp [hp] at hb
            · have := hX ⟨j, hj⟩ ⟨k, hk⟩
              simpa [hp] using this
      have k2_realize {n m : ℕ} (ell : ShopKind) (I : Instance n m) (a : Fin n → Fin m)
          (Q : SchedComplexity.Shops.ShopInstance n m) (hQ : Q = realize ell I a) :
          (∀ j, (Q.ops j).length = (I.shop.ops j).length) ∧ Q.release = I.shop.release ∧ Q.prec = I.shop.prec ∧
          (∀ (j : Fin n) (r : ℕ) (h : r < (Q.ops j).length) (h' : r < (I.shop.ops j).length),
            Q.proc ⟨j, ⟨r, h⟩⟩ = ((I.shop.ops j)[r]).2 ∧ (ell = .identical → Q.mach ⟨j, ⟨r, h⟩⟩ = a j) ∧
            (ell ≠ .identical → Q.mach ⟨j, ⟨r, h⟩⟩ = ((I.shop.ops j)[r]).1)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec
        by_cases he : ell = .identical
        · have : Q = { I.shop with ops := fun j => (I.shop.ops j).map (fun e => (a j, e.2)) } := by
            rw [hQ]; exact if_pos he
          subst this
          refine ⟨fun j => by simp, rfl, rfl, fun j r h h' => ⟨?_, fun _ => ?_, fun h => absurd he h⟩⟩
          · simp [SchedComplexity.Shops.ShopInstance.proc]
          · simp [SchedComplexity.Shops.ShopInstance.mach]
        · have : Q = I.shop := by
            rw [hQ]; exact if_neg he
          subst this
          refine ⟨fun j => rfl, rfl, rfl, fun j r h h' => ⟨?_, fun h => absurd h he, fun _ => ?_⟩⟩
          · simp [SchedComplexity.Shops.ShopInstance.proc]
          · simp [SchedComplexity.Shops.ShopInstance.mach]
      have k2_crit {n m : ℕ} (k : Criterion) (I : Instance n m) (Q : SchedComplexity.Shops.ShopInstance n m)
          (S : Q.Op → ℕ) (y : Bound k) (hV : ValueLE I Q S k y) (Cc D Wt : ℕ → ℕ)
          (hCc : ∀ j : Fin n, Cc j = Q.completion S j) (hD : ∀ j : Fin n, D j = I.due j)
          (hW : ∀ j : Fin n, Wt j = I.weight j) :
          ∃ (Ys Ya : ℕ) (VV : ℕ → ℕ),
          ((k = .cmax → ∀ j < n, Cc j ≤ Ya) ∧
          (k = .lmax → Ys ≤ 1 ∧ (Ys = 1 → 1 ≤ Ya)) ∧
          (k = .lmax → ∀ j < n, (Ys = 0 → Cc j ≤ D j + Ya) ∧ (Ys = 1 → Cc j + Ya ≤ D j)) ∧
          (k = .sumWC → ∀ j < n, Cc j ≤ VV j) ∧
          (k = .sumWT → ∀ j < n, Cc j ≤ D j + VV j) ∧
          (k = .sumWU → ∀ j < n, Cc j ≤ D j ∨ 1 ≤ VV j) ∧
          ((k = .sumWC ∨ k = .sumWT ∨ k = .sumWU) → ∑ j ∈ Finset.range n, Wt j * VV j ≤ Ya)) ∧
          (y = yOf k Ys Ya ∧ thresholdNumbers k y = (if k = .lmax then [Ys] else []) ++ [Ya]) ∧
          Ys ≤ 1 ∧ ∀ K, (∀ j, Cc j ≤ K) → ∀ j, VV j ≤ K + 1 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize
        cases k with
        | cmax =>
          refine ⟨0, y, fun _ => 0, ⟨fun _ j hj => ?_, ?_⟩, ⟨rfl, by simp [thresholdNumbers]⟩, by omega, by simp⟩
          · have h := hV ⟨j, hj⟩
            have h2 := hCc ⟨j, hj⟩
            simp only at h2
            rw [h2]; exact h
          · simp
        | sumWC =>
          refine ⟨0, y, Cc, ⟨by simp, by simp, by simp, fun _ j hj => le_rfl, by simp, by simp, fun _ => ?_⟩,
            ⟨rfl, by simp [thresholdNumbers]⟩, by omega, fun K hK j => (hK j).trans (by omega)⟩
          have h : (∑ j, (I.weight j : ℤ) * (Q.completion S j : ℤ)) ≤ ((y : ℕ) : ℤ) := hV
          rw [Finset.sum_range]
          simp only [hCc, hW]
          exact_mod_cast h
        | lmax =>
          have h : ∀ j, lateness I Q S j ≤ (y : ℤ) := hV
          have h' : ∀ j < n, (Cc j : ℤ) - D j ≤ (y : ℤ) := by
            intro j hj
            have := h ⟨j, hj⟩
            unfold lateness at this
            rw [← hCc, ← hD] at this
            exact this
          have key : ∀ z : ℤ, (∀ j < n, (Cc j : ℤ) - D j ≤ z) → ∃ Ys Ya : ℕ, (Ys ≤ 1 ∧ (Ys = 1 → 1 ≤ Ya)) ∧
              (∀ j < n, (Ys = 0 → Cc j ≤ D j + Ya) ∧ (Ys = 1 → Cc j + Ya ≤ D j)) ∧
              (z = if Ys = 1 then -(Ya : ℤ) else (Ya : ℤ)) ∧ Ys = (if z < 0 then 1 else 0) ∧ Ya = z.natAbs := by
            intro z hz
            by_cases hn : z < 0
            · refine ⟨1, z.natAbs, by omega, fun j hj => ?_, ?_, ?_, rfl⟩
              · have := hz j hj
                omega
              · simp only [if_true]; omega
              · simp [hn]
            · refine ⟨0, z.natAbs, by omega, fun j hj => ?_, ?_, ?_, rfl⟩
              · have := hz j hj
                omega
              · simp only [zero_ne_one, if_false]; omega
              · simp [hn]
          obtain ⟨Ys, Ya, e1, e2, e3, e4, e5⟩ := key y h'
          refine ⟨Ys, Ya, fun _ => 0, ⟨by simp, fun _ => e1, fun _ => e2, by simp, by simp, by simp, by simp⟩,
            ⟨e3, ?_⟩, e1.1, by simp⟩
          simp only [thresholdNumbers, if_true]
          rw [e4, e5]
          rfl
        | sumWT =>
          refine ⟨0, y, fun j => Cc j - D j, ⟨by simp, by simp, by simp, by simp, fun _ j hj => by dsimp only; omega, by simp, fun _ => ?_⟩,
            ⟨rfl, by simp [thresholdNumbers]⟩, by omega, fun K hK j => by have := hK j; dsimp only; omega⟩
          have h : (∑ j, (I.weight j : ℤ) * tardiness I Q S j) ≤ ((y : ℕ) : ℤ) := hV
          have h2 : ∀ j : Fin n, tardiness I Q S j = ((Cc j - D j : ℕ) : ℤ) := by
            intro j
            unfold tardiness lateness
            rw [hCc, hD]
            omega
          rw [Finset.sum_range]
          simp only [h2, ← hW] at h
          exact_mod_cast h
        | sumWU =>
          refine ⟨0, y, fun j => if Cc j ≤ D j then 0 else 1, ⟨by simp, by simp, by simp, by simp, by simp, fun _ j hj => ?_, fun _ => ?_⟩,
            ⟨rfl, by simp [thresholdNumbers]⟩, by omega, fun K hK j => by dsimp only; split_ifs <;> omega⟩
          · by_cases h : Cc j ≤ D j
            · exact Or.inl h
            · right; simp [h]
          have h : (∑ j, I.weight j * lateIndicator I Q S j) ≤ (y : ℕ) := hV
          rw [Finset.sum_range]
          simp only [hCc, hD, hW]
          exact h
      have k2_sched {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ) (hf : Q.IsFeasible S)
          (M Rel : ℕ → ℕ) (X Mq Pr : ℕ → ℕ → ℕ) (hM : ∀ j : Fin n, M j = (Q.ops j).length)
          (hRel : ∀ j : Fin n, Rel j = Q.release j)
          (hPr : ∀ (j : Fin n) (r : Fin (Q.ops j).length), Pr j r = Q.proc ⟨j, r⟩)
          (hMq : ∀ (j : Fin n) (r : Fin (Q.ops j).length), Mq j r = (Q.mach ⟨j, r⟩).val)
          (hX : ∀ j k : Fin n, X j k = 1 → (j, k) ∈ Q.prec) :
          ∃ (Cc B : ℕ → ℕ) (St : ℕ → ℕ → ℕ),
            (∀ j : Fin n, Cc j = Q.completion S j) ∧ (∀ j : Fin n, B j = beginning Q S j) ∧
            ((∀ j < n, ∀ r < M j, Rel j ≤ St j r) ∧
            (∀ j < n, ∀ r, r + 1 < M j → St j r + Pr j r ≤ St j (r + 1)) ∧
            (∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', ¬ (j = j' ∧ r = r') → Mq j r = Mq j' r' →
              St j r + Pr j r ≤ St j' r' ∨ St j' r' + Pr j' r' ≤ St j r) ∧
            (∀ j < n, ∀ k < n, X j k = 1 → ∀ r < M k, Cc j ≤ St k r) ∧
            (∀ j < n, ∀ r < M j, St j r + Pr j r ≤ Cc j) ∧
            (∀ j < n, 0 < M j → St j 0 = B j)) ∧
            (CommonOrder Q S → ∃ Pos : ℕ → ℕ, (∀ j, Pos j ≤ n) ∧ (∀ j < n, ∀ j' < n, Pos j = Pos j' → j = j') ∧
              ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', Pos j < Pos j' → Mq j r = Mq j' r' →
                St j r + Pr j r ≤ St j' r') ∧
            (∀ K K', (∀ o, S o ≤ K) → (∀ o, Q.proc o ≤ K') → ∀ j, B j ≤ K ∧ Cc j ≤ K + K' ∧ ∀ r, St j r ≤ K) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_rank k2_prec k2_realize k2_crit
        obtain ⟨Cc, hCc, hCcb⟩ := k2_ext (fun j => Q.completion S j)
        obtain ⟨B, hB, hBb⟩ := k2_ext (fun j => beginning Q S j)
        obtain ⟨St, hSt, hStb⟩ := k2_ext2 (fun j => (Q.ops j).length) (fun j r => S ⟨j, r⟩)
        have hop : ∀ j, ∀ hj : j < n, ∀ r < M j, ∃ r' : Fin (Q.ops ⟨j, hj⟩).length, r'.val = r ∧
            St j r = S ⟨⟨j, hj⟩, r'⟩ ∧ Pr j r = Q.proc ⟨⟨j, hj⟩, r'⟩ ∧ Mq j r = (Q.mach ⟨⟨j, hj⟩, r'⟩).val := by
          intro j hj r hr
          have h2 : r < (Q.ops ⟨j, hj⟩).length := by
            have := hM ⟨j, hj⟩
            simp only at this
            omega
          exact ⟨⟨r, h2⟩, rfl, hSt ⟨j, hj⟩ ⟨r, h2⟩, hPr ⟨j, hj⟩ ⟨r, h2⟩, hMq ⟨j, hj⟩ ⟨r, h2⟩⟩
        obtain ⟨f1, f2, f3, f4⟩ := hf
        have hne : ∀ o o' : Q.Op, ¬ (o.1.val = o'.1.val ∧ o.2.val = o'.2.val) → o ≠ o' := by
          intro o o' h e
          subst e
          exact h ⟨rfl, rfl⟩
        refine ⟨Cc, B, St, hCc, hB, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · intro j hj r hr
          obtain ⟨r', e1, e2, e3, e4⟩ := hop j hj r hr
          rw [e2]
          have := f1 ⟨⟨j, hj⟩, r'⟩
          have h2 := hRel ⟨j, hj⟩
          simp only at this h2
          omega
        · intro j hj r hr
          obtain ⟨r', e1, e2, e3, e4⟩ := hop j hj r (by omega)
          obtain ⟨r2, d1, d2, d3, d4⟩ := hop j hj (r + 1) hr
          rw [e2, e3, d2]
          exact f2 ⟨j, hj⟩ r' r2 (by omega)
        · intro j hj r hr j' hj' r' hr' h1 h2
          obtain ⟨r1, e1, e2, e3, e4⟩ := hop j hj r hr
          obtain ⟨r2, d1, d2, d3, d4⟩ := hop j' hj' r' hr'
          rw [e2, e3, d2, d3]
          refine f3 _ _ (hne _ _ ?_) (Fin.ext ?_)
          · simp only [e1, d1]; exact h1
          · rw [← e4, ← d4]; exact h2
        · intro j hj k hk hjk r hr
          obtain ⟨r1, e1, e2, e3, e4⟩ := hop k hk r hr
          have h2 := hCc ⟨j, hj⟩
          simp only at h2
          rw [e2, h2]
          exact f4 _ _ (hX ⟨j, hj⟩ ⟨k, hk⟩ hjk) r1
        · intro j hj r hr
          obtain ⟨r1, e1, e2, e3, e4⟩ := hop j hj r hr
          have h2 := hCc ⟨j, hj⟩
          simp only at h2
          rw [e2, e3, h2]
          exact Finset.le_sup (f := fun r : Fin (Q.ops ⟨j, hj⟩).length => S ⟨⟨j, hj⟩, r⟩ + Q.proc ⟨⟨j, hj⟩, r⟩)
            (Finset.mem_univ r1)
        · intro j hj hr
          obtain ⟨r1, e1, e2, e3, e4⟩ := hop j hj 0 hr
          have h2 := hB ⟨j, hj⟩
          simp only at h2
          have h3 : 0 < (Q.ops ⟨j, hj⟩).length := by have := r1.2; omega
          rw [e2, h2]
          unfold beginning
          rw [dif_pos h3]
          congr 2
          exact Fin.ext e1
        · rintro ⟨π, hπ⟩
          obtain ⟨Pos, hPos, hPosb⟩ := k2_ext (fun j => (π.symm j).val)
          refine ⟨Pos, hPosb n (fun j => (π.symm j).2.le), ?_, ?_⟩
          · intro j hj j' hj' h
            have h1 := hPos ⟨j, hj⟩
            have h2 := hPos ⟨j', hj'⟩
            simp only at h1 h2
            rw [h1, h2] at h
            have := π.symm.injective (Fin.ext h)
            simpa using this
          · intro j hj r hr j' hj' r' hr' h hm
            obtain ⟨r1, e1, e2, e3, e4⟩ := hop j hj r hr
            obtain ⟨r2, d1, d2, d3, d4⟩ := hop j' hj' r' hr'
            have h1 := hPos ⟨j, hj⟩
            have h2 := hPos ⟨j', hj'⟩
            simp only at h1 h2
            rw [h1, h2] at h
            rw [e2, e3, d2]
            refine hπ (π.symm ⟨j, hj⟩) (π.symm ⟨j', hj'⟩) _ _ h (by simp) (by simp) (Fin.ext ?_)
            rw [← e4, ← d4]; exact hm
        · intro K K' hK hK' j
          refine ⟨hBb K (fun j => ?_) j, hCcb _ (fun j => ?_) j, fun r => hStb K (fun j r => hK _) j r⟩
          · unfold beginning
            split_ifs
            · exact hK _
            · omega
          · exact Finset.sup_le (fun r _ => Nat.add_le_add (hK _) (hK' _))
      have complete_NH {n m : ℕ} (P : Problem) (I : Instance n m) (y : Bound P.criterion)
          (hm : P.machines.Allows m) (hs : HasShape P.shopKind I) (hd : DataRestrictions P.parameters I)
          (hM : Meets P.shopKind P.parameters P.criterion I y) :
          ∃ (Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ),
            NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X ∧
            Link P I y Ys Ya M Rel Wt D Mch Pr X ∧ Ys ≤ 1 ∧
            (∀ s, s = n + m + Ys + Ya + ∑ j, I.shop.release j + ∑ j, ((I.shop.ops j).map Prod.snd).sum + ∑ j, I.weight j + ∑ j, I.due j →
              Gt ≤ 1 ∧ ∀ j, L j = Nat.size (Wt j) ∧ Rel j ≤ s ∧ Wt j ≤ s ∧ D j ≤ s ∧ B j ≤ 2 * s ∧ Cc j ≤ 2 * s ∧ Rank j ≤ s ∧ Pos j ≤ s ∧ Asg j ≤ s ∧
                VV j ≤ 2 * s + 1 ∧ ∀ r, Mch j r ≤ s ∧ Pr j r ≤ s ∧ St j r ≤ 2 * s ∧ X j r ≤ 1 ) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R
        classical
        obtain ⟨a, S, hcS, hSb⟩ := compress P.shopKind P.parameters P.criterion I y hM
        obtain ⟨Q, hQ⟩ : ∃ Q, Q = realize P.shopKind I a := ⟨_, rfl⟩
        revert S
        rw [← hQ]
        intro S hcS hSb
        obtain ⟨hf, hco, hnw, hdl, hval⟩ := hcS
        obtain ⟨q1, q2, q3, q4⟩ := k2_realize P.shopKind I a Q hQ
        obtain ⟨M, hMe, -⟩ := k2_ext (fun j => (I.shop.ops j).length)
        obtain ⟨Rel, hRel, hRelb⟩ := k2_ext (fun j => I.shop.release j)
        obtain ⟨Wt, hWt, hWtb⟩ := k2_ext (fun j => I.weight j)
        obtain ⟨D, hD, hDb⟩ := k2_ext (fun j => I.due j)
        obtain ⟨Asg, hAsg, hAsgb⟩ := k2_ext (fun j => (a j).val)
        obtain ⟨Mch, hMch, hMchb⟩ := k2_ext2 (fun j => (I.shop.ops j).length) (fun j r => ((I.shop.ops j)[r]).1.val)
        obtain ⟨Pr, hPr, hPrb⟩ := k2_ext2 (fun j => (I.shop.ops j).length) (fun j r => ((I.shop.ops j)[r]).2)
        obtain ⟨X, hX, hXb⟩ := k2_ext2 (fun _ : Fin n => n) (fun j k => if (j, k) ∈ I.shop.prec then 1 else 0)
        beta_reduce at hMe hRel hWt hD hAsg hMch hPr hX
        obtain ⟨hac, Gt, hGt, hG1, hG2⟩ := k2_prec P.parameters I hd X hX
        obtain ⟨Rank0, hR1, hR2⟩ := k2_rank I.shop.prec hac
        obtain ⟨Rank, hRank, hRankb⟩ := k2_ext Rank0
        have hX1 : ∀ j k : Fin n, X j k = 1 → (j, k) ∈ I.shop.prec := by
          intro j k h
          rw [hX] at h
          by_contra hc
          simp [hc] at h
        obtain ⟨Mq, hMqd⟩ : ∃ Mq : ℕ → ℕ → ℕ, Mq = fun j r => if P.shopKind = .identical then Asg j else Mch j r := ⟨_, rfl⟩
        have hPrQ : ∀ (j : Fin n) (r : Fin (Q.ops j).length), Pr j r = Q.proc ⟨j, r⟩ := by
          rintro j ⟨r, hr⟩
          have hr' : r < (I.shop.ops j).length := by rw [← q1]; exact hr
          rw [(q4 j r hr hr').1]
          exact hPr j ⟨r, hr'⟩
        have hMqQ : ∀ (j : Fin n) (r : Fin (Q.ops j).length), Mq j r = (Q.mach ⟨j, r⟩).val := by
          rintro j ⟨r, hr⟩
          have hr' : r < (I.shop.ops j).length := by rw [← q1]; exact hr
          rw [hMqd]
          by_cases hid : P.shopKind = .identical
          · rw [(q4 j r hr hr').2.1 hid]
            simp only [hid, if_true]
            exact hAsg j
          · rw [(q4 j r hr hr').2.2 hid]
            simp only [hid, if_false]
            exact hMch j ⟨r, hr'⟩
        have hMQ : ∀ j : Fin n, M j = (Q.ops j).length := fun j => by rw [hMe, q1]
        obtain ⟨Cc, B, St, hCc, hB, ⟨g1, g2, g3, g4, g5, g6⟩, hcom, hbd⟩ := k2_sched Q S hf M Rel X Mq Pr hMQ
          (fun j => by rw [hRel, q2]) hPrQ hMqQ (fun j k h => by rw [q3]; exact hX1 j k h)
        obtain ⟨Ys, Ya, VV, hcr, hy, hYs, hVV⟩ := k2_crit P.criterion I Q S y hval Cc D Wt hCc hD hWt
        obtain ⟨Pos, hPosb, hPos⟩ : ∃ Pos : ℕ → ℕ, (∀ j, Pos j ≤ n) ∧ (P.shopKind = .permutation →
            (∀ j < n, ∀ j' < n, Pos j = Pos j' → j = j') ∧
              ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', Pos j < Pos j' → Mq j r = Mq j' r' →
                St j r + Pr j r ≤ St j' r') := by
          by_cases hp : P.shopKind = .permutation
          · obtain ⟨Pos, h1, h2, h3⟩ := hcom (hco hp)
            exact ⟨Pos, h1, fun _ => ⟨h2, h3⟩⟩
          · exact ⟨fun _ => 0, by simp, fun h => absurd h hp⟩
        have hrI : ∀ j, ∀ hj : j < n, ∀ r < M j, r < (I.shop.ops ⟨j, hj⟩).length := by
          intro j hj r hr
          have := hMe ⟨j, hj⟩
          simp only at this
          omega
        have hm0 : 1 ≤ m := by
          cases hc : P.machines with
          | fixed c => rw [hc] at hm; exact hm.1
          | «variable» => rw [hc] at hm; exact hm
        have hXe : ∀ j k : Fin n, X j k = if (j, k) ∈ I.shop.prec then 1 else 0 := hX
        have hflow : 2 ≤ m → (P.shopKind = .flow ∨ P.shopKind = .permutation) → ∀ j < n, M j = m ∧ ∀ r < M j, Mch j r = r := by
          intro h2 hk j hj
          have hF : IsFlow I := by
            unfold HasShape at hs
            rw [if_neg (by omega)] at hs
            rcases hk with hk | hk <;> rw [hk] at hs <;> exact hs
          have hl := hF ⟨j, hj⟩
          have hl2 : (I.shop.ops ⟨j, hj⟩).length = m := by
            have := congrArg List.length hl
            simpa using this
          have h3 := hMe ⟨j, hj⟩
          simp only at h3
          refine ⟨by rw [h3, hl2], fun r hr => ?_⟩
          have hr' := hrI j hj r hr
          have h4 := hMch ⟨j, hj⟩ ⟨r, hr'⟩
          simp only at h4
          rw [h4]
          have h5 : ((I.shop.ops ⟨j, hj⟩).map Prod.fst)[r]? = (List.ofFn (fun i : Fin m => i))[r]? := by rw [hl]
          have hrm : r < m := by omega
          simp [hr', hrm] at h5
          simpa using congrArg Fin.val h5
        have hident : 2 ≤ m → P.shopKind = .identical → ∀ j < n, M j = 1 ∧ ∀ r < M j, Mch j r = 0 := by
          intro h2 hk j hj
          have hF : IsIdenticalInput I := by
            unfold HasShape at hs
            rw [if_neg (by omega), hk] at hs
            exact hs
          have h3 := hMe ⟨j, hj⟩
          simp only at h3
          refine ⟨by rw [h3, hF.1], fun r hr => ?_⟩
          have hr' := hrI j hj r hr
          have h4 := hMch ⟨j, hj⟩ ⟨r, hr'⟩
          simp only at h4
          rw [h4]
          exact hF.2 ⟨j, hj⟩ _ (List.getElem_mem _)
        obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := hd
        refine ⟨Ys, Ya, Gt, M, fun j => Nat.size (Wt j), Rel, Wt, D, B, Cc, Rank, Pos, Asg, VV, Mch, Pr, St, X,
          ⟨⟨hm0, ?_, ?_, ?_, hflow, hident, ?_, ?_, ?_, ?_, hG1, hG2, ?_, ?_, ?_⟩,
           ⟨g1, g2, ?_, ?_, ?_, g4, g5, g6, ?_, fun h => (hPos h).1, ?_, ?_⟩, hcr, ?_⟩,
          ⟨?_, ?_, ?_, hy⟩, hYs, ?_⟩
        · intro c hc
          rw [hc] at hm
          exact hm.2
        · intro j hj r hr
          have h4 := hMch ⟨j, hj⟩ ⟨r, hrI j hj r hr⟩
          simp only at h4
          rw [h4]
          exact Fin.is_lt _
        · intro h1 j hj
          unfold HasShape at hs
          rw [if_pos h1] at hs
          exact (hMe ⟨j, hj⟩).trans (hs _)
        · intro h1 h2 j hj
          rw [if_neg h1, if_pos h2] at hd1
          exact (hRel ⟨j, by omega⟩).trans (hd1 _ hj)
        · intro h1 h2 j hj
          rw [if_neg h1, if_neg h2] at hd1
          exact (hRel ⟨j, by omega⟩).trans (hd1 _)
        · intro j hj k hk
          exact hXb 1 (fun j k => by split_ifs <;> omega) j k
        · intro j hj k hk h
          have h1 := hRank ⟨j, hj⟩
          have h2 := hRank ⟨k, hk⟩
          simp only at h1 h2
          rw [h1, h2]
          exact hR1 _ _ (hX1 ⟨j, hj⟩ ⟨k, hk⟩ h)
        · intro b hb j hj
          have h3 := hMe ⟨j, hj⟩
          simp only at h3
          rw [h3]
          exact hd3 b hb _
        · intro b hb j hj r hr
          have h4 := hPr ⟨j, hj⟩ ⟨r, hrI j hj r hr⟩
          simp only at h4
          rw [h4]
          exact hd4 b hb ⟨j, hj⟩ _ (List.getElem_mem _)
        · intro h j hj
          exact (hWt ⟨j, hj⟩).trans (hd5 h _)
        · intro h j hj
          have h4 := hAsg ⟨j, hj⟩
          simp only at h4
          rw [h4]
          exact Fin.is_lt _
        · intro h j hj r hr j' hj' r' hr' hne he
          refine g3 j hj r hr j' hj' r' hr' hne ?_
          rw [hMqd]
          simp only [h, if_true]
          exact he
        · intro h j hj r hr j' hj' r' hr' hne he
          refine g3 j hj r hr j' hj' r' hr' hne ?_
          rw [hMqd]
          simp only [h, if_false]
          exact he
        · intro h j hj hM1
          have h1 := hnw h ⟨j, hj⟩
          rw [← hCc, ← hB] at h1
          have h2 := hMQ ⟨j, hj⟩
          simp only at h1 h2
          rw [h1, h2, Finset.sum_range]
          congr 1
          exact Finset.sum_congr rfl (fun r _ => (hPrQ ⟨j, hj⟩ r).symm)
        · intro h j hj r hr j' hj' r' hr' hne he
          refine (hPos h).2 j hj r hr j' hj' r' hr' hne ?_
          rw [hMqd]
          simp only [h, reduceCtorEq, if_false]
          exact he
        · intro h j hj
          have h1 := hdl h ⟨j, hj⟩
          rw [← hCc, ← hD] at h1
          exact h1
        · intro j
          exact Nat.lt_size_self _
        · intro j
          exact ⟨hMe j, hRel j, hWt j, hD j⟩
        · intro j r h
          exact ⟨hMch j ⟨r, h⟩, hPr j ⟨r, h⟩⟩
        · intro j k
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rw [hXe, if_pos h]
          · rw [hXe, if_neg h]
        · intro s hs'
          refine ⟨hGt, fun j => ?_⟩
          have b1 : ∀ (f : Fin n → ℕ) (j : Fin n), f j ≤ ∑ j, f j := fun f j =>
            Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hPI : ∀ (j : Fin n) (r : Fin (I.shop.ops j).length),
              ((I.shop.ops j)[r]).2 ≤ ∑ j, ((I.shop.ops j).map Prod.snd).sum := by
            intro j r
            refine le_trans ?_ (b1 (fun j => ((I.shop.ops j).map Prod.snd).sum) j)
            exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.getElem_mem _))
          have hbj := hbd _ (∑ j, ((I.shop.ops j).map Prod.snd).sum) hSb (by
            rintro ⟨j, r, hr⟩
            have hr' : r < (I.shop.ops j).length := by rw [← q1]; exact hr
            rw [(q4 j r hr hr').1]
            exact hPI j ⟨r, hr'⟩)
          have hC2 : ∀ j, Cc j ≤ 2 * s := fun j => by have := (hbj j).2.1; omega
          refine ⟨rfl, (hRelb _ (b1 I.shop.release) j).trans (by omega), (hWtb _ (b1 I.weight) j).trans (by omega),
            (hDb _ (b1 I.due) j).trans (by omega), by have := (hbj j).1; omega, hC2 j,
            (hRankb n hR2 j).trans (by omega), (hPosb j).trans (by omega),
            (hAsgb m (fun j => (a j).2.le) j).trans (by omega), hVV _ hC2 j, fun r => ⟨?_, ?_, ?_, ?_⟩⟩
          · exact (hMchb m (fun j r => ((I.shop.ops j)[r]).1.2.le) j r).trans (by omega)
          · exact (hPrb _ hPI j r).trans (by omega)
          · have := (hbj j).2.2 r
            omega
          · exact hXb 1 (fun j k => by split_ifs <;> omega) j r
      have S1_mem (n : ℕ) (M L : ℕ → ℕ) :
          (0,0,0) ∈ keys n M L ∧ (1,0,0) ∈ keys n M L ∧ (14,0,0) ∈ keys n M L ∧ (15,0,0) ∈ keys n M L ∧
          (∀ j, j ≤ n → (2,j,0) ∈ keys n M L) ∧ (∀ j, j < n → (3,j,0) ∈ keys n M L) ∧ (∀ j, j < n → (4,j,0) ∈ keys n M L) ∧
          (∀ j, j < n → ∀ r, r ≤ M j → (5,j,r) ∈ keys n M L) ∧ (∀ j, j < n → ∀ r, r < M j → (6,j,r) ∈ keys n M L) ∧
          (∀ j, j < n → ∀ r, r < M j → (7,j,r) ∈ keys n M L) ∧ (∀ j, j < n → ∀ k, k < n → (10,j,k) ∈ keys n M L) ∧
          (∀ j, j < n → (12,j,0) ∈ keys n M L) ∧ (∀ j, j < n → (13,j,0) ∈ keys n M L) ∧
          (∀ j, j ≤ n → (16,j,0) ∈ keys n M L) ∧ (∀ j, j < n → ∀ t, t ≤ L j → (17,j,t) ∈ keys n M L) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH
        simp only [mem_keys]
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> simp <;> omega
      have S1_v (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (K J T : ℕ) (h : (K,J,T) ∈ keys n M L) :
          f (K,J,T) 0 = K ∧ f (K,J,T) 1 = J ∧ f (K,J,T) 2 = T ∧ f (K,J,T) 5 = n ∧ f (K,J,T) 9 = M J ∧ f (K,J,T) 10 = L J := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem
        obtain ⟨h1, h2, h3, h4⟩ := hk _ h
        simp only [keyOf, Prod.mk.injEq] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3, h4⟩
      have S1_job (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (K J T K' T' : ℕ) (h : (K,J,T) ∈ keys n M L) (h' : (K',J,T') ∈ keys n M L) :
          f (K,J,T) 11 = f (K',J,T') 11 ∧ f (K,J,T) 12 = f (K',J,T') 12 ∧ f (K,J,T) 13 = f (K',J,T') 13 ∧
          f (K,J,T) 14 = f (K',J,T') 14 ∧ f (K,J,T) 15 = f (K',J,T') 15 ∧ f (K,J,T) 16 = f (K',J,T') 16 ∧
          f (K,J,T) 17 = f (K',J,T') 17 ∧ f (K,J,T) 18 = f (K',J,T') 18 ∧ f (K,J,T) 19 = f (K',J,T') 19 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem
        have v := S1_v P n M L f hk hR _ _ _ h
        have v' := S1_v P n M L f hk hR _ _ _ h'
        exact ((hR _ h _ h').1.2.1 (v.2.1.trans v'.2.1.symm)).2.2
      have S1_glob (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (a b : (ℕ × ℕ × ℕ)) (h : a ∈ keys n M L) (h' : b ∈ keys n M L) :
          f a 6 = f b 6 ∧ f a 7 = f b 7 ∧ f a 8 = f b 8 ∧ f a 27 = f b 27 := (hR _ h _ h').1.1.2
      have S1_op (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (j r : ℕ) (hj : j < n) (hr : r < M j) :
          f (6,j,r) 20 = f (7,j,r) 20 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_job S1_glob
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        have v := S1_v P n M L f hk hR _ _ _ (m6 j hj r hr)
        have v' := S1_v P n M L f hk hR _ _ _ (m7 j hj r hr)
        have := (hR _ (m6 j hj r hr) _ (m7 j hj r hr)).1.2.2.1
        omega
      have S1_ps (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (j : ℕ) (hj : j < n) (r : ℕ) (hr : r ≤ M j) :
          f (5,j,r) 23 = ∑ i ∈ Finset.range r, f (7,j,i) 21 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_job S1_glob S1_op
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        induction r with
        | zero =>
          have v := S1_v P n M L f hk hR _ _ _ (m5 j hj 0 hr)
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h,-⟩ := (hR _ (m5 j hj 0 hr) _ (m5 j hj 0 hr)).1
          simp; omega
        | succ r ih =>
          have e := ih (by omega)
          have v := S1_v P n M L f hk hR _ _ _ (m5 j hj (r+1) hr)
          have v' := S1_v P n M L f hk hR _ _ _ (m5 j hj r (by omega))
          have v'' := S1_v P n M L f hk hR _ _ _ (m7 j hj r (by omega))
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h1,-⟩ := (hR _ (m7 j hj r (by omega)) _ (m5 j hj (r+1) hr)).1
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h2⟩ := (hR _ (m5 j hj r (by omega)) _ (m7 j hj r (by omega))).1
          rw [Finset.sum_range_succ, ← e]
          omega
      have S1_tr (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (j : ℕ) (hj : j < n) (t : ℕ) (ht : t ≤ L j) :
          f (17,j,t) 26 + f (17,j,t) 24 * f (17,j,t) 25 = f (16,j,0) 26 + f (2,j,0) 12 * f (2,j,0) 19 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_glob S1_op S1_ps
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        induction t with
        | zero =>
          have v := S1_v P n M L f hk hR _ _ _ (m17 j hj 0 ht)
          have v' := S1_v P n M L f hk hR _ _ _ (m16 j hj.le)
          have e := S1_job P n M L f hk hR _ _ _ _ _ (m17 j hj 0 ht) (m2 j hj.le)
          obtain ⟨-,-,-,-,-,-,-,-,h,-⟩ := (hR _ (m16 j hj.le) _ (m17 j hj 0 ht)).2.2.2
          obtain ⟨h1, h2, h3⟩ := h v'.1 v.1 (v'.2.1.trans v.2.1.symm) v.2.2.1
          rw [h1, h2, h3, e.2.1, e.2.2.2.2.2.2.2.2]
        | succ t ih =>
          have e := ih (by omega)
          have v := S1_v P n M L f hk hR _ _ _ (m17 j hj (t+1) ht)
          have v' := S1_v P n M L f hk hR _ _ _ (m17 j hj t (by omega))
          obtain ⟨-,-,-,-,-,-,-,-,-,h,-⟩ := (hR _ (m17 j hj t (by omega)) _ (m17 j hj (t+1) ht)).2.2.2
          obtain ⟨h1, h2⟩ := h v'.1 v.1 (v'.2.1.trans v.2.1.symm) (by rw [v.2.2.1, v'.2.2.1])
          rw [← e, h1]
          rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> ring
      have S1_acc (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (j : ℕ) (hj : j ≤ n) :
          f (16,j,0) 26 = ∑ i ∈ Finset.range j, f (2,i,0) 12 * f (2,i,0) 19 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_job S1_glob S1_op S1_ps
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        induction j with
        | zero =>
          have v' := S1_v P n M L f hk hR _ _ _ (m16 0 hj)
          obtain ⟨-,-,-,-,-,-,-,h,-⟩ := (hR _ (m16 0 hj) _ (m16 0 hj)).2.2.2
          simp; omega
        | succ j ih =>
          have e := ih (by omega)
          have t := S1_tr P n M L f hk hR j (by omega) (L j) le_rfl
          have v := S1_v P n M L f hk hR _ _ _ (m16 (j+1) hj)
          have v' := S1_v P n M L f hk hR _ _ _ (m17 j (by omega) (L j) le_rfl)
          obtain ⟨-,-,-,-,-,-,-,-,-,-,h1,h2⟩ := (hR _ (m17 j (by omega) (L j) le_rfl) _ (m16 (j+1) hj)).2.2.2
          have h3 := h1 v'.1 (v'.2.2.1.trans v'.2.2.2.2.2.symm)
          rw [h3, e, zero_mul, add_zero] at t
          rw [Finset.sum_range_succ, ← t]
          omega
      have S1_N1 (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) :
          (1 ≤ f (0,0,0) 6 ∧ (∀ c, P.machines = .fixed c → f (0,0,0) 6 = c) ∧ (∀ j < n, ∀ r < M j, f (7,j,r) 20 < f (0,0,0) 6) ∧
          (f (0,0,0) 6 = 1 → ∀ j < n, M j = 1) ∧
          (2 ≤ f (0,0,0) 6 → (P.shopKind = .flow ∨ P.shopKind = .permutation) → ∀ j < n, M j = f (0,0,0) 6 ∧ ∀ r < M j, f (7,j,r) 20 = r) ∧
          (2 ≤ f (0,0,0) 6 → P.shopKind = .identical → ∀ j < n, M j = 1 ∧ ∀ r < M j, f (7,j,r) 20 = 0) ∧
          (Feature.releaseAll ∉ P.parameters → Feature.releaseLast ∈ P.parameters → ∀ j, j + 1 < n → f (2,j,0) 11 = 0) ∧
          (Feature.releaseAll ∉ P.parameters → Feature.releaseLast ∉ P.parameters → ∀ j < n, f (2,j,0) 11 = 0) ∧
          (∀ j < n, ∀ k < n, f (10,j,k) 3 ≤ 1) ∧
          (∀ j < n, ∀ k < n, f (10,j,k) 3 = 1 → f (2,j,0) 16 < f (2,k,0) 16) ∧
          (Feature.precedence ∉ P.parameters → Feature.tree ∈ P.parameters →
            (f (0,0,0) 27 = 0 → ∀ j < n, ∀ j' < n, ∀ k < n, f (10,j,k) 3 = 1 → f (10,j',k) 3 = 1 → j = j') ∧
            (1 ≤ f (0,0,0) 27 → ∀ j < n, ∀ k < n, ∀ k' < n, f (10,j,k) 3 = 1 → f (10,j,k') 3 = 1 → k = k')) ∧
          (Feature.precedence ∉ P.parameters → Feature.tree ∉ P.parameters → ∀ j < n, ∀ k < n, f (10,j,k) 3 = 0) ∧
          (∀ b, Feature.operations b ∈ P.parameters → ∀ j < n, M j ≤ b) ∧
          (∀ b, Feature.processing b ∈ P.parameters → ∀ j < n, ∀ r < M j, 1 ≤ f (7,j,r) 21 ∧ f (7,j,r) 21 ≤ b) ∧
          (Feature.unitWeights ∈ P.parameters → ∀ j < n, f (2,j,0) 12 = 1)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_tr
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        have V := S1_v P n M L f hk hR
        have J := S1_job P n M L f hk hR
        have GLB := fun (a : (ℕ × ℕ × ℕ)) (h : a ∈ keys n M L) => S1_glob P n M L f hk hR a (0,0,0) h m0
        have O := S1_op P n M L f hk hR
        have PS := S1_ps P n M L f hk hR
        have AC := S1_acc P n M L f hk hR
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · have ha := m0
          have hb := m0
          obtain ⟨c,-⟩ := (hR _ ha _ hb).2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro c0 hc0
          have ha := m0
          have hb := m0
          obtain ⟨-,c,-⟩ := (hR _ ha _ hb).2.1
          replace c := c c0 hc0
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro j hj r hr
          have ha := m6 j hj r hr
          have hb := m6 j hj r hr
          obtain ⟨-,-,c,-⟩ := (hR _ ha _ hb).2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have o := O j r hj hr
          omega
        · intro h1 j hj
          have ha := m4 j hj
          have hb := m4 j hj
          obtain ⟨-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h1 h2 j hj
          constructor
          · have ha := m4 j hj
            have hb := m4 j hj
            obtain ⟨-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
            replace c := c (by have := GLB _ ha; omega) h2
            have va := V _ _ _ ha
            have vb := V _ _ _ hb
            have ga := GLB _ ha
            have gb := GLB _ hb
            omega
          · intro r hr
            have ha := m6 j hj r hr
            have hb := m6 j hj r hr
            obtain ⟨-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
            replace c := c (by have := GLB _ ha; omega) h2
            have va := V _ _ _ ha
            have vb := V _ _ _ hb
            have ga := GLB _ ha
            have gb := GLB _ hb
            have o := O j r hj hr
            omega
        · intro h1 h2 j hj
          constructor
          · have ha := m4 j hj
            have hb := m4 j hj
            obtain ⟨-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
            replace c := c (by have := GLB _ ha; omega) h2
            have va := V _ _ _ ha
            have vb := V _ _ _ hb
            have ga := GLB _ ha
            have gb := GLB _ hb
            omega
          · intro r hr
            have ha := m6 j hj r hr
            have hb := m6 j hj r hr
            obtain ⟨-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
            replace c := c (by have := GLB _ ha; omega) h2
            have va := V _ _ _ ha
            have vb := V _ _ _ hb
            have ga := GLB _ ha
            have gb := GLB _ hb
            have o := O j r hj hr
            omega
        · intro h1 h2 j hj
          have ha := m3 j (by omega)
          have hb := m3 j (by omega)
          obtain ⟨-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          replace c := c h1 h2
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro h1 h2 j hj
          have ha := m3 j (by omega)
          have hb := m3 j (by omega)
          obtain ⟨-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          replace c := c h1 h2
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro j hj k hk
          have ha := m10 j hj k hk
          have hb := m10 j hj k hk
          obtain ⟨-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro j hj k hk h
          have ha := m10 j hj k hk
          have hb := m2 k hk.le
          obtain ⟨-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro h1 h2
          constructor
          · intro hg j hj j' hj' k hk e e'
            have ha := m10 j hj k hk
            have hb := m10 j' hj' k hk
            obtain ⟨-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
            replace c := c h1 h2
            have va := V _ _ _ ha
            have vb := V _ _ _ hb
            have ga := GLB _ ha
            have gb := GLB _ hb
            omega
          · intro hg j hj k hk k' hk' e e'
            have ha := m10 j hj k hk
            have hb := m10 j hj k' hk'
            obtain ⟨-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
            replace c := c h1 h2
            have va := V _ _ _ ha
            have vb := V _ _ _ hb
            have ga := GLB _ ha
            have gb := GLB _ hb
            omega
        · intro h1 h2 j hj k hk
          have ha := m10 j hj k hk
          have hb := m10 j hj k hk
          obtain ⟨-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          replace c := c h1 h2
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro b hb0 j hj
          have ha := m4 j hj
          have hb := m4 j hj
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          replace c := c _ hb0 b rfl
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro b hb0 j hj r hr
          have ha := m7 j hj r hr
          have hb := m7 j hj r hr
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.1
          replace c := c _ hb0 b rfl
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj
          have ha := m12 j hj
          have hb := m12 j hj
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,c⟩ := (hR _ ha _ hb).2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
      have S1_N2 (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) :
          ((∀ j < n, ∀ r < M j, f (2,j,0) 11 ≤ f (7,j,r) 22) ∧
          (∀ j < n, ∀ r, r + 1 < M j → f (7,j,r) 22 + f (7,j,r) 21 ≤ f (7,j,(r + 1)) 22) ∧
          (P.shopKind = .identical → ∀ j < n, f (2,j,0) 18 < f (0,0,0) 6) ∧
          (P.shopKind = .identical → ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', ¬ (j = j' ∧ r = r') → f (2,j,0) 18 = f (2,j',0) 18 →
            f (7,j,r) 22 + f (7,j,r) 21 ≤ f (7,j',r') 22 ∨ f (7,j',r') 22 + f (7,j',r') 21 ≤ f (7,j,r) 22) ∧
          (P.shopKind ≠ .identical → ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', ¬ (j = j' ∧ r = r') → f (7,j,r) 20 = f (7,j',r') 20 →
            f (7,j,r) 22 + f (7,j,r) 21 ≤ f (7,j',r') 22 ∨ f (7,j',r') 22 + f (7,j',r') 21 ≤ f (7,j,r) 22) ∧
          (∀ j < n, ∀ k < n, f (10,j,k) 3 = 1 → ∀ r < M k, f (2,j,0) 15 ≤ f (7,k,r) 22) ∧
          (∀ j < n, ∀ r < M j, f (7,j,r) 22 + f (7,j,r) 21 ≤ f (2,j,0) 15) ∧
          (∀ j < n, 0 < M j → f (7,j,0) 22 = f (2,j,0) 14) ∧
          (Feature.noWait ∈ P.parameters → ∀ j < n, 1 ≤ M j → f (2,j,0) 15 = f (2,j,0) 14 + ∑ r ∈ Finset.range (M j), f (7,j,r) 21) ∧
          (P.shopKind = .permutation → ∀ j < n, ∀ j' < n, f (2,j,0) 17 = f (2,j',0) 17 → j = j') ∧
          (P.shopKind = .permutation → ∀ j < n, ∀ r < M j, ∀ j' < n, ∀ r' < M j', f (2,j,0) 17 < f (2,j',0) 17 → f (7,j,r) 20 = f (7,j',r') 20 →
            f (7,j,r) 22 + f (7,j,r) 21 ≤ f (7,j',r') 22) ∧
          (Feature.deadlines ∈ P.parameters → ∀ j < n, f (2,j,0) 15 ≤ f (2,j,0) 13)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_tr S1_N1
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        have V := S1_v P n M L f hk hR
        have J := S1_job P n M L f hk hR
        have GLB := fun (a : (ℕ × ℕ × ℕ)) (h : a ∈ keys n M L) => S1_glob P n M L f hk hR a (0,0,0) h m0
        have O := S1_op P n M L f hk hR
        have PS := S1_ps P n M L f hk hR
        have AC := S1_acc P n M L f hk hR
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · intro j hj r hr
          have ha := m7 j hj r hr
          have hb := m7 j hj r hr
          obtain ⟨c,-⟩ := (hR _ ha _ hb).2.2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro j hj r hr
          have ha := m7 j hj r (by omega)
          have hb := m7 j hj (r+1) hr
          obtain ⟨-,c,-⟩ := (hR _ ha _ hb).2.2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj r hr j' hj' r' hr' hne e
          have ha := m7 j hj r hr
          have hb := m7 j' hj' r' hr'
          obtain ⟨-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          have jb := J _ _ _ _ _ hb (m2 j' (by omega))
          omega
        · intro h j hj r hr j' hj' r' hr' hne e
          have ha := m7 j hj r hr
          have hb := m7 j' hj' r' hr'
          obtain ⟨-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          have jb := J _ _ _ _ _ hb (m2 j' (by omega))
          omega
        · intro j hj k hk e r hr
          have ha := m10 j hj k hk
          have hb := m7 k hk r hr
          obtain ⟨-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro j hj r hr
          have ha := m7 j hj r hr
          have hb := m7 j hj r hr
          obtain ⟨-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro j hj hr
          have ha := m7 j hj 0 hr
          have hb := m7 j hj 0 hr
          obtain ⟨-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro h j hj h1
          have ha := m5 j hj (M j) le_rfl
          have hb := m5 j hj (M j) le_rfl
          obtain ⟨-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          rw [← PS j hj (M j) le_rfl]
          omega
        · intro h j hj j' hj' e
          have ha := m2 j hj.le
          have hb := m2 j' hj'.le
          obtain ⟨-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj r hr j' hj' r' hr' e1 e2
          have ha := m7 j hj r hr
          have hb := m7 j' hj' r' hr'
          obtain ⟨-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          have jb := J _ _ _ _ _ hb (m2 j' (by omega))
          omega
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,c⟩ := (hR _ ha _ hb).2.2.1
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
      have S1_N3 (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) :
          ((P.criterion = .cmax → ∀ j < n, f (2,j,0) 15 ≤ f (0,0,0) 8) ∧
          (P.criterion = .lmax → f (0,0,0) 7 ≤ 1 ∧ (f (0,0,0) 7 = 1 → 1 ≤ f (0,0,0) 8)) ∧
          (P.criterion = .lmax → ∀ j < n, (f (0,0,0) 7 = 0 → f (2,j,0) 15 ≤ f (2,j,0) 13 + f (0,0,0) 8) ∧ (f (0,0,0) 7 = 1 → f (2,j,0) 15 + f (0,0,0) 8 ≤ f (2,j,0) 13)) ∧
          (P.criterion = .sumWC → ∀ j < n, f (2,j,0) 15 ≤ f (2,j,0) 19) ∧
          (P.criterion = .sumWT → ∀ j < n, f (2,j,0) 15 ≤ f (2,j,0) 13 + f (2,j,0) 19) ∧
          (P.criterion = .sumWU → ∀ j < n, f (2,j,0) 15 ≤ f (2,j,0) 13 ∨ 1 ≤ f (2,j,0) 19) ∧
          ((P.criterion = .sumWC ∨ P.criterion = .sumWT ∨ P.criterion = .sumWU) → ∑ j ∈ Finset.range n, f (2,j,0) 12 * f (2,j,0) 19 ≤ f (0,0,0) 8)) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_tr S1_N1 S1_N2
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        have V := S1_v P n M L f hk hR
        have J := S1_job P n M L f hk hR
        have GLB := fun (a : (ℕ × ℕ × ℕ)) (h : a ∈ keys n M L) => S1_glob P n M L f hk hR a (0,0,0) h m0
        have O := S1_op P n M L f hk hR
        have PS := S1_ps P n M L f hk hR
        have AC := S1_acc P n M L f hk hR
        refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h
          have ha := m0
          have hb := m0
          obtain ⟨-,c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨-,-,c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h j hj
          have ha := m2 j hj.le
          have hb := m2 j hj.le
          obtain ⟨-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro h
          have ha := m16 n le_rfl
          have hb := m16 n le_rfl
          obtain ⟨-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).2.2.2
          replace c := c h
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          rw [← AC n le_rfl]
          omega
      have S1_flag (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) (k : (ℕ × ℕ × ℕ)) (h : k ∈ keys n M L) :
          f k 4 = if gKey (decide (P.criterion = .lmax)) k then 1 else 0 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3
        obtain ⟨K, J, T⟩ := k
        have v := S1_v P n M L f hk hR _ _ _ h
        obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,h1,h2,-⟩ := (hR _ h _ h).1
        rw [v.1] at h1 h2
        have hK := (mem_keys n M L K J T).1 h
        simp only [gKey, decide_eq_true_eq]
        by_cases hl : P.criterion = .lmax
        · simp only [hl, and_true, not_true, and_false, or_false] at h1 h2 ⊢
          split_ifs with hc
          · exact h1 hc
          · apply h2; omega
        · simp only [hl, and_true, not_false_iff, and_false, or_false] at h1 h2 ⊢
          split_ifs with hc
          · exact h1 hc
          · apply h2; omega
      have sound_NH (P : Problem) (n : ℕ) (M L : ℕ → ℕ) (f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ))
          (hk : ∀ k ∈ keys n M L, keyOf (f k) = k ∧ f k 5 = n ∧ f k 9 = M k.2.1 ∧ f k 10 = L k.2.1)
          (hR : ∀ a ∈ keys n M L, ∀ b ∈ keys n M L, RSpec P (f a) (f b)) :
          ∃ (m Ys Ya Gt : ℕ) (L' Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ),
            NH P n m Ys Ya Gt M L' Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X ∧
            (∀ k ∈ keys n M L, f k 4 = if gKey (decide (P.criterion = .lmax)) k then 1 else 0) ∧
            f (0,0,0) 3 = n ∧ f (1,0,0) 3 = m ∧ (∀ j < n, f (3,j,0) 3 = Rel j) ∧ (∀ j < n, f (4,j,0) 3 = M j) ∧
            (∀ j < n, ∀ r < M j, f (6,j,r) 3 = Mch j r) ∧ (∀ j < n, ∀ r < M j, f (7,j,r) 3 = Pr j r) ∧
            (∀ j < n, ∀ k < n, f (10,j,k) 3 = X j k) ∧ (∀ j < n, f (12,j,0) 3 = Wt j) ∧ (∀ j < n, f (13,j,0) 3 = D j) ∧
            f (14,0,0) 3 = Ys ∧ f (15,0,0) 3 = Ya := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_tr
        obtain ⟨m0, m1, m14, m15, m2, m3, m4, m5, m6, m7, m10, m12, m13, m16, m17⟩ := S1_mem n M L
        have V := S1_v P n M L f hk hR
        have J := S1_job P n M L f hk hR
        have GLB := fun (a : (ℕ × ℕ × ℕ)) (h : a ∈ keys n M L) => S1_glob P n M L f hk hR a (0,0,0) h m0
        have O := S1_op P n M L f hk hR
        have PS := S1_ps P n M L f hk hR
        have AC := S1_acc P n M L f hk hR
        refine ⟨f (0,0,0) 6, f (0,0,0) 7, f (0,0,0) 8, f (0,0,0) 27, fun j => Nat.size (f (2,j,0) 12),
          fun j => f (2,j,0) 11, fun j => f (2,j,0) 12, fun j => f (2,j,0) 13, fun j => f (2,j,0) 14, fun j => f (2,j,0) 15,
          fun j => f (2,j,0) 16, fun j => f (2,j,0) 17, fun j => f (2,j,0) 18, fun j => f (2,j,0) 19,
          fun j r => f (7,j,r) 20, fun j r => f (7,j,r) 21, fun j r => f (7,j,r) 22, fun j k => f (10,j,k) 3,
          ⟨S1_N1 P n M L f hk hR, S1_N2 P n M L f hk hR, S1_N3 P n M L f hk hR, fun j => Nat.lt_size_self _⟩,
          S1_flag P n M L f hk hR, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
        · have ha := m0
          have hb := m0
          obtain ⟨-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · have ha := m1
          have hb := m1
          obtain ⟨-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro j hj
          beta_reduce
          have ha := m3 j hj
          have hb := m3 j hj
          obtain ⟨-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro j hj
          beta_reduce
          have ha := m4 j hj
          have hb := m4 j hj
          obtain ⟨-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro j hj r hr
          beta_reduce
          have ha := m6 j hj r hr
          have hb := m6 j hj r hr
          obtain ⟨-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have o := O j r hj hr
          omega
        · intro j hj r hr
          beta_reduce
          have ha := m7 j hj r hr
          have hb := m7 j hj r hr
          obtain ⟨-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · intro j hj
          beta_reduce
          have ha := m12 j hj
          have hb := m12 j hj
          obtain ⟨-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · intro j hj
          beta_reduce
          have ha := m13 j hj
          have hb := m13 j hj
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          have ja := J _ _ _ _ _ ha (m2 j (by omega))
          omega
        · have ha := m14
          have hb := m14
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
        · have ha := m15
          have hb := m15
          obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,c,-⟩ := (hR _ ha _ hb).1
          have va := V _ _ _ ha
          have vb := V _ _ _ hb
          have ga := GLB _ ha
          have gb := GLB _ hb
          omega
      have S2_inst (n m : ℕ) (M Rel Wt D : ℕ → ℕ) (Mch Pr X : ℕ → ℕ → ℕ)
          (hM : ∀ j < n, ∀ r < M j, Mch j r < m) :
          ∃ I : Instance n m, (∀ j : Fin n, (I.shop.ops j).length = M j) ∧
            (∀ (j : Fin n) (r : ℕ) (h : r < (I.shop.ops j).length), ((I.shop.ops j)[r]).1.val = Mch j r ∧ ((I.shop.ops j)[r]).2 = Pr j r) ∧
            (∀ j : Fin n, I.shop.release j = Rel j) ∧ (∀ j : Fin n, I.weight j = Wt j) ∧ (∀ j : Fin n, I.due j = D j) ∧
            (∀ j k : Fin n, (j, k) ∈ I.shop.prec ↔ X j k = 1) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH
        classical
        refine ⟨{ shop := { ops := fun j => List.ofFn (fun r : Fin (M j) => ((⟨Mch j r, hM j j.2 r r.2⟩ : Fin m), Pr j r))
                            release := fun j => Rel j
                            prec := Finset.univ.filter (fun e => X e.1 e.2 = 1) }
                  weight := fun j => Wt j
                  due := fun j => D j }, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j; simp
        · intro j r h; simp
        · intro j; rfl
        · intro j; rfl
        · intro j; rfl
        · intro j k; simp
      have S2_acyc {n : ℕ} (s : Finset (Fin n × Fin n)) (Rank : ℕ → ℕ)
          (h : ∀ j k : Fin n, (j, k) ∈ s → Rank j < Rank k) (j : Fin n) :
          ¬ Relation.TransGen (fun a b => (a, b) ∈ s) j j := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst
        intro ht
        have key : ∀ a b : Fin n, Relation.TransGen (fun a b => (a, b) ∈ s) a b → Rank a < Rank b := by
          intro a b hab
          induction hab with
          | single h1 => exact h _ _ h1
          | tail _ h2 ih => exact lt_trans ih (h _ _ h2)
        exact lt_irrefl _ (key _ _ ht)
      have S2_thr (k : Criterion) (Ys Ya : ℕ) (h : k = .lmax → Ys ≤ 1 ∧ (Ys = 1 → 1 ≤ Ya)) :
          thresholdNumbers k (yOf k Ys Ya) = (if k = .lmax then [Ys] else []) ++ [Ya] := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc
        cases k
        case lmax =>
          obtain ⟨h1, h2⟩ := h rfl
          have : Ys = 0 ∨ Ys = 1 := by omega
          rcases this with h0 | h0
          · subst h0
            simp [thresholdNumbers, yOf]
          · subst h0
            have := h2 rfl
            simp [thresholdNumbers, yOf]
            omega
        all_goals simp [thresholdNumbers, yOf]
      have S2_order {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ) (Pos : ℕ → ℕ)
          (hinj : ∀ j < n, ∀ j' < n, Pos j = Pos j' → j = j')
          (h : ∀ o o' : Q.Op, Pos o.1 < Pos o'.1 → Q.mach o = Q.mach o' → S o + Q.proc o ≤ S o') : CommonOrder Q S := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr
        refine ⟨Tuple.sort (fun j : Fin n => Pos j), ?_⟩
        intro a b o o' hab ho ho' hm
        apply h o o' _ hm
        rw [ho, ho']
        have h1 := Tuple.monotone_sort (fun j : Fin n => Pos j) hab.le
        simp only [Function.comp] at h1
        refine lt_of_le_of_ne h1 ?_
        intro he
        have := hinj _ (Fin.is_lt _) _ (Fin.is_lt _) he
        have h3 := (Tuple.sort (fun j : Fin n => Pos j)).injective (Fin.ext this)
        exact absurd h3 (ne_of_lt hab)
      have S2_compl_le {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ) (j : Fin n) (c : ℕ)
          (h : ∀ r : Fin (Q.ops j).length, S ⟨j, r⟩ + Q.proc ⟨j, r⟩ ≤ c) : Q.completion S j ≤ c := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order
        unfold SchedComplexity.Shops.ShopInstance.completion
        exact Finset.sup_le (fun r _ => h r)
      have S2_chain (St Pr : ℕ → ℕ) (M : ℕ) (h : ∀ r, r + 1 < M → St r + Pr r ≤ St (r + 1)) (r : ℕ) (hr : r < M) :
          St 0 + ∑ i ∈ Finset.range r, Pr i ≤ St r := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le
        induction r with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ]
          have := ih (by omega)
          have := h r hr
          omega
      have S2_value {n m : ℕ} (I : Instance n m) (Q : SchedComplexity.Shops.ShopInstance n m) (S : Q.Op → ℕ) (k : Criterion)
          (Ys Ya : ℕ) (Wt D Cc VV : ℕ → ℕ)
          (hw : ∀ j : Fin n, I.weight j = Wt j) (hd : ∀ j : Fin n, I.due j = D j)
          (hC : ∀ j : Fin n, Q.completion S j ≤ Cc j)
          (h : (k = .cmax → ∀ j < n, Cc j ≤ Ya) ∧
          (k = .lmax → Ys ≤ 1 ∧ (Ys = 1 → 1 ≤ Ya)) ∧
          (k = .lmax → ∀ j < n, (Ys = 0 → Cc j ≤ D j + Ya) ∧ (Ys = 1 → Cc j + Ya ≤ D j)) ∧
          (k = .sumWC → ∀ j < n, Cc j ≤ VV j) ∧
          (k = .sumWT → ∀ j < n, Cc j ≤ D j + VV j) ∧
          (k = .sumWU → ∀ j < n, Cc j ≤ D j ∨ 1 ≤ VV j) ∧
          ((k = .sumWC ∨ k = .sumWT ∨ k = .sumWU) → ∑ j ∈ Finset.range n, Wt j * VV j ≤ Ya)) :
          ValueLE I Q S k (yOf k Ys Ya) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
        cases k
        case cmax =>
          intro j
          exact (hC j).trans (h1 rfl j j.2)
        case lmax =>
          intro j
          obtain ⟨h2a, h2b⟩ := h2 rfl
          obtain ⟨h3a, h3b⟩ := h3 rfl j j.2
          have hc := hC j
          have hdj := hd j
          simp only [lateness, yOf]
          split_ifs with hs
          · have := h3b hs; omega
          · have := h3a (by omega); omega
        case sumWC =>
          have hs := h7 (by simp)
          rw [← Fin.sum_univ_eq_sum_range (fun j => Wt j * VV j) n] at hs
          have hs' : ((∑ j : Fin n, Wt j * VV j : ℕ) : ℤ) ≤ (Ya : ℤ) := by exact_mod_cast hs
          simp only [ValueLE, yOf]
          refine le_trans ?_ hs'
          push_cast
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hw j]
          have := (hC j).trans (h4 rfl j j.2)
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by positivity)
        case sumWT =>
          have hs := h7 (by simp)
          rw [← Fin.sum_univ_eq_sum_range (fun j => Wt j * VV j) n] at hs
          have hs' : ((∑ j : Fin n, Wt j * VV j : ℕ) : ℤ) ≤ (Ya : ℤ) := by exact_mod_cast hs
          simp only [ValueLE, yOf]
          refine le_trans ?_ hs'
          push_cast
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hw j]
          have := (hC j).trans (h5 rfl j j.2)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdj := hd j
          simp only [tardiness, lateness]
          refine max_le (by positivity) ?_
          omega
        case sumWU =>
          have hs := h7 (by simp)
          rw [← Fin.sum_univ_eq_sum_range (fun j => Wt j * VV j) n] at hs
          simp only [ValueLE, yOf]
          refine le_trans ?_ hs
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hw j]
          refine Nat.mul_le_mul_left _ ?_
          have hdj := hd j
          have hc := hC j
          unfold lateIndicator
          split_ifs with hl
          · exact Nat.zero_le _
          · rcases h6 rfl j j.2 with h8 | h8
            · omega
            · exact h8
      have S2_core {n m : ℕ} (Q : SchedComplexity.Shops.ShopInstance n m)
          (M Rel Cc B : ℕ → ℕ) (Pr St : ℕ → ℕ → ℕ) (nw : Prop)
          (hlen : ∀ j : Fin n, (Q.ops j).length = M j)
          (hpr : ∀ (j : Fin n) (r : Fin (Q.ops j).length), Q.proc ⟨j, r⟩ = Pr j r)
          (hrel : ∀ j : Fin n, Q.release j = Rel j)
          (hprec : ∀ j k : Fin n, (j, k) ∈ Q.prec → ∀ r < M k, Cc j ≤ St k r)
          (hmach : ∀ o o' : Q.Op, ¬ ((o.1 : ℕ) = o'.1 ∧ (o.2 : ℕ) = o'.2) → Q.mach o = Q.mach o' →
            St o.1 o.2 + Pr o.1 o.2 ≤ St o'.1 o'.2 ∨ St o'.1 o'.2 + Pr o'.1 o'.2 ≤ St o.1 o.2)
          (h1 : ∀ j < n, ∀ r < M j, Rel j ≤ St j r)
          (h2 : ∀ j < n, ∀ r, r + 1 < M j → St j r + Pr j r ≤ St j (r + 1))
          (h3 : ∀ j < n, ∀ r < M j, St j r + Pr j r ≤ Cc j)
          (h4 : ∀ j < n, 0 < M j → St j 0 = B j)
          (h5 : nw → ∀ j < n, 1 ≤ M j → Cc j = B j + ∑ r ∈ Finset.range (M j), Pr j r) :
          Q.IsFeasible (fun o => St o.1 o.2) ∧ (∀ j : Fin n, Q.completion (fun o => St o.1 o.2) j ≤ Cc j) ∧
          (nw → ∀ j, Q.completion (fun o => St o.1 o.2) j = beginning Q (fun o => St o.1 o.2) j +
            ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_value
        have hC : ∀ j : Fin n, Q.completion (fun o => St o.1 o.2) j ≤ Cc j := by
          intro j
          apply S2_compl_le
          intro r
          rw [hpr]
          exact h3 j j.2 r (by rw [← hlen]; exact r.2)
        refine ⟨⟨?_, ?_, ?_, ?_⟩, hC, ?_⟩
        · intro o
          rw [hrel]
          exact h1 o.1 o.1.2 o.2 (by rw [← hlen]; exact o.2.2)
        · intro j r r' hr
          rw [hpr]
          have := h2 j j.2 r (by rw [← hr, ← hlen]; exact r'.2)
          simp only [hr]
          exact this
        · intro o o' hne hm
          obtain ⟨j, r⟩ := o
          obtain ⟨j', r'⟩ := o'
          rw [hpr, hpr]
          refine hmach _ _ ?_ hm
          rintro ⟨ha, hb⟩
          apply hne
          have hj : j = j' := Fin.ext ha
          subst hj
          have hr : r = r' := Fin.ext hb
          subst hr
          rfl
        · intro j k hjk r'
          exact (hC j).trans (hprec j k hjk r' (by rw [← hlen]; exact r'.2))
        · intro hnw j
          have hsum : ∑ r : Fin (Q.ops j).length, Q.proc ⟨j, r⟩ = ∑ r ∈ Finset.range (M j), Pr j r := by
            rw [← hlen j, ← Fin.sum_univ_eq_sum_range (fun r => Pr j r)]
            exact Finset.sum_congr rfl (fun r _ => hpr j r)
          rw [hsum]
          by_cases hM : 0 < M j
          · have hl : 0 < (Q.ops j).length := by rw [hlen]; exact hM
            have hb : beginning Q (fun o => St o.1 o.2) j = B j := by
              unfold beginning
              rw [dif_pos hl]
              exact h4 j j.2 hM
            rw [hb]
            apply le_antisymm
            · rw [← h5 hnw j j.2 hM]; exact hC j
            · have hlt : M j - 1 < (Q.ops j).length := by rw [hlen]; omega
              have hle : St j (M j - 1) + Q.proc ⟨j, ⟨M j - 1, hlt⟩⟩ ≤ Q.completion (fun o => St o.1 o.2) j := by
                unfold SchedComplexity.Shops.ShopInstance.completion
                exact Finset.le_sup (f := fun r : Fin (Q.ops j).length => St j r + Q.proc ⟨j, r⟩) (Finset.mem_univ ⟨M j - 1, hlt⟩)
              rw [hpr] at hle
              have hch := S2_chain (St j) (Pr j) (M j) (h2 j j.2) (M j - 1) (by omega)
              rw [h4 j j.2 hM] at hch
              have hsp : ∑ r ∈ Finset.range (M j), Pr j r = ∑ r ∈ Finset.range (M j - 1), Pr j r + Pr j (M j - 1) := by
                rw [← Finset.sum_range_succ]
                congr 2
                omega
              rw [hsp]
              simp only at hle
              omega
          · have hM0 : M j = 0 := by omega
            have hl : ¬ 0 < (Q.ops j).length := by rw [hlen]; exact hM
            have hb : beginning Q (fun o => St o.1 o.2) j = 0 := by
              unfold beginning
              rw [dif_neg hl]
            rw [hb, hM0]
            simp only [Finset.range_zero, Finset.sum_empty, add_zero]
            refine Nat.le_zero.mp ?_
            apply S2_compl_le
            intro r
            exact absurd (lt_of_le_of_lt (Nat.zero_le _) r.2) hl
      have S2_prec {n m : ℕ} (P : Problem) (I : Instance n m) (Gt : ℕ) (Rank : ℕ → ℕ) (X : ℕ → ℕ → ℕ)
          (hX : ∀ j k : Fin n, (j, k) ∈ I.shop.prec ↔ X j k = 1)
          (h1 : ∀ j < n, ∀ k < n, X j k = 1 → Rank j < Rank k)
          (h2 : Feature.precedence ∉ P.parameters → Feature.tree ∈ P.parameters →
            (Gt = 0 → ∀ j < n, ∀ j' < n, ∀ k < n, X j k = 1 → X j' k = 1 → j = j') ∧
            (1 ≤ Gt → ∀ j < n, ∀ k < n, ∀ k' < n, X j k = 1 → X j k' = 1 → k = k'))
          (h3 : Feature.precedence ∉ P.parameters → Feature.tree ∉ P.parameters → ∀ j < n, ∀ k < n, X j k = 0) :
          (if Feature.precedence ∈ P.parameters then
           ∀ j : Fin n, ¬ Relation.TransGen (fun a b => (a, b) ∈ I.shop.prec) j j
         else if Feature.tree ∈ P.parameters then I.shop.IsBranching
         else I.shop.prec = ∅) := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_thr S2_order S2_compl_le S2_chain S2_value S2_core
        have hac : ∀ j : Fin n, ¬ Relation.TransGen (fun a b => (a, b) ∈ I.shop.prec) j j :=
          S2_acyc _ Rank (fun j k hjk => h1 j j.2 k k.2 ((hX j k).1 hjk))
        split_ifs with hp ht
        · exact hac
        · refine ⟨hac, ?_⟩
          obtain ⟨ha, hb⟩ := h2 hp ht
          rcases Nat.eq_zero_or_pos Gt with hG | hG
          · left
            intro k
            rw [Finset.card_le_one]
            rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab'
            rw [Finset.mem_filter] at hab hab'
            obtain ⟨hab, e⟩ := hab
            obtain ⟨hab', e'⟩ := hab'
            simp only at e e'
            subst e
            subst e'
            have := ha hG a a.2 a' a'.2 _ (Fin.is_lt _) ((hX _ _).1 hab) ((hX _ _).1 hab')
            rw [Fin.ext this]
          · right
            intro k
            rw [Finset.card_le_one]
            rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab'
            rw [Finset.mem_filter] at hab hab'
            obtain ⟨hab, e⟩ := hab
            obtain ⟨hab', e'⟩ := hab'
            simp only at e e'
            subst e
            subst e'
            have := hb hG _ (Fin.is_lt _) b b.2 b' b'.2 ((hX _ _).1 hab) ((hX _ _).1 hab')
            rw [Fin.ext this]
        · rw [Finset.eq_empty_iff_forall_notMem]
          rintro ⟨a, b⟩ hab
          have e1 := (hX _ _).1 hab
          have e2 := h3 hp ht a a.2 b b.2
          omega
      have sound_inst (P : Problem) (n m Ys Ya Gt : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) (hP : P.Valid) :
          ∃ (I : Instance n m) (y : Bound P.criterion), P.machines.Allows m ∧ HasShape P.shopKind I ∧ DataRestrictions P.parameters I ∧
            Meets P.shopKind P.parameters P.criterion I y ∧ Link P I y Ys Ya M Rel Wt D Mch Pr X := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_acyc S2_compl_le S2_chain
        obtain ⟨⟨hm, hfix, hMch, hone, hflow, hid, hrl, hrn, hX1, hrank, htree, hnone, hopb, hprb, huw⟩,
          ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩, hcrit, hL⟩ := h
        obtain ⟨I, hlen, hent, hrel, hwt, hdue, hX⟩ := S2_inst n m M Rel Wt D Mch Pr X hMch
        refine ⟨I, yOf P.criterion Ys Ya, ?_, ?_, ?_, ?_, ?_⟩
        · cases hmc : P.machines with
          | fixed c => exact ⟨hm, hfix c hmc⟩
          | «variable» => exact hm
        · unfold HasShape
          have hfl : 2 ≤ m → (P.shopKind = .flow ∨ P.shopKind = .permutation) → IsFlow I := by
            intro h2 hk j
            obtain ⟨e1, e2⟩ := hflow h2 hk j j.2
            apply List.ext_getElem
            · simp [hlen, e1]
            · intro r hr hr'
              simp only [List.length_map] at hr
              simp only [List.getElem_map, List.getElem_ofFn]
              apply Fin.ext
              rw [(hent j r hr).1]
              exact e2 r (by rw [← hlen]; exact hr)
          split_ifs with hm1
          · intro j
            rw [hlen]
            exact hone hm1 j j.2
          · have h2 : 2 ≤ m := by omega
            cases hk : P.shopKind with
            | flow => exact hfl h2 (Or.inl hk)
            | permutation => exact hfl h2 (Or.inr hk)
            | general => trivial
            | identical =>
              refine ⟨fun j => ?_, fun j e he => ?_⟩
              · rw [hlen]; exact (hid h2 hk j j.2).1
              · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
                rw [(hent j r hr).1]
                exact (hid h2 hk j j.2).2 r (by rw [← hlen]; exact hr)
        · refine ⟨?_, S2_prec P I Gt Rank X hX hrank htree hnone, ?_, ?_, ?_⟩
          · split_ifs with ha hb
            · intro j hj
              rw [hrel]
              exact hrl ha hb j hj
            · intro j
              rw [hrel]
              exact hrn ha hb j j.2
          · intro b hb j
            rw [hlen]
            exact hopb b hb j j.2
          · intro b hb j e he
            obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
            rw [(hent j r hr).2]
            exact hprb b hb j j.2 r (by rw [← hlen]; exact hr)
          · intro hu j
            rw [hwt]
            exact huw hu j j.2
        · have hprecI : ∀ j k : Fin n, (j, k) ∈ I.shop.prec → ∀ r < M k, Cc j ≤ St k r :=
            fun j k hjk => g6 j j.2 k k.2 ((hX j k).1 hjk)
          by_cases hk : P.shopKind = .identical
          · have hQ : realize P.shopKind I (fun j => ⟨Asg j, g3 hk j j.2⟩) =
                { I.shop with ops := fun j => (I.shop.ops j).map (fun e => ((⟨Asg j, g3 hk j j.2⟩ : Fin m), e.2)) } := if_pos hk
            refine ⟨fun j => ⟨Asg j, g3 hk j j.2⟩, fun o => St o.1 o.2, ?_⟩
            rw [hQ]
            generalize hQ' : ({ I.shop with ops := fun j => (I.shop.ops j).map (fun e => ((⟨Asg j, g3 hk j j.2⟩ : Fin m), e.2)) } :
              SchedComplexity.Shops.ShopInstance n m) = Q
            have q1 : ∀ j : Fin n, (Q.ops j).length = M j := by
              subst hQ'; intro j; simp [hlen]
            have q2 : ∀ (j : Fin n) (r : Fin (Q.ops j).length), Q.proc ⟨j, r⟩ = Pr j r := by
              subst hQ'; intro j r
              have hr : r.val < (I.shop.ops j).length := by have := r.2; simpa using this
              have := (hent j r hr).2
              simp only [SchedComplexity.Shops.ShopInstance.proc, List.get_eq_getElem, List.getElem_map]
              exact this
            have q3 : ∀ j : Fin n, Q.release j = Rel j := by
              subst hQ'; exact hrel
            have q4 : ∀ o : Q.Op, (Q.mach o).val = Asg o.1 := by
              subst hQ'; intro o
              simp [SchedComplexity.Shops.ShopInstance.mach]
            have q5 : ∀ j k : Fin n, (j, k) ∈ Q.prec → ∀ r < M k, Cc j ≤ St k r := by
              subst hQ'; exact hprecI
            obtain ⟨c1, c2, c3⟩ := S2_core Q M Rel Cc B Pr St (Feature.noWait ∈ P.parameters) q1 q2 q3 q5
              (fun o o' hne hmm => g4 hk o.1 o.1.2 o.2 (by rw [← q1]; exact o.2.2) o'.1 o'.1.2 o'.2 (by rw [← q1]; exact o'.2.2) hne
                (by rw [← q4, ← q4, hmm])) g1 g2 g7 g8 g9
            refine ⟨c1, fun hp => ?_, c3, fun hd j => ?_, ?_⟩
            · rw [hk] at hp; exact absurd hp (by decide)
            · rw [hdue]; exact (c2 j).trans (g12 hd j j.2)
            · exact S2_value I Q _ P.criterion Ys Ya Wt D Cc VV hwt hdue c2 hcrit
          · have hQ : realize P.shopKind I (fun _ => ⟨0, hm⟩) = I.shop := if_neg hk
            refine ⟨fun _ => ⟨0, hm⟩, fun o => St o.1 o.2, ?_⟩
            rw [hQ]
            have q2 : ∀ (j : Fin n) (r : Fin (I.shop.ops j).length), I.shop.proc ⟨j, r⟩ = Pr j r :=
              fun j r => (hent j r r.2).2
            have q4 : ∀ o : I.shop.Op, (I.shop.mach o).val = Mch o.1 o.2 := fun o => (hent o.1 o.2 o.2.2).1
            obtain ⟨c1, c2, c3⟩ := S2_core I.shop M Rel Cc B Pr St (Feature.noWait ∈ P.parameters) hlen q2 hrel hprecI
              (fun o o' hne hmm => g5 hk o.1 o.1.2 o.2 (by rw [← hlen]; exact o.2.2) o'.1 o'.1.2 o'.2 (by rw [← hlen]; exact o'.2.2) hne
                (by rw [← q4, ← q4, hmm])) g1 g2 g7 g8 g9
            refine ⟨c1, fun hp => ?_, c3, fun hd j => ?_, ?_⟩
            · refine S2_order _ _ Pos (g10 hp) ?_
              intro o o' hpos hmm
              rw [show I.shop.proc o = Pr o.1 o.2 from q2 o.1 o.2]
              exact g11 hp o.1 o.1.2 o.2 (by rw [← hlen]; exact o.2.2) o'.1 o'.1.2 o'.2 (by rw [← hlen]; exact o'.2.2) hpos
                (by rw [← q4, ← q4, hmm])
            · rw [hdue]; exact (c2 j).trans (g12 hd j j.2)
            · exact S2_value I I.shop _ P.criterion Ys Ya Wt D Cc VV hwt hdue c2 hcrit
        · refine ⟨fun j => ⟨(hlen j).symm, (hrel j).symm, (hwt j).symm, (hdue j).symm⟩,
            fun j r hr => ⟨(hent j r hr).1.symm, (hent j r hr).2.symm⟩, fun j k => ⟨(hX j k).1, fun hn => ?_⟩, rfl,
            S2_thr P.criterion Ys Ya hcrit.2.1⟩
          have e1 := hX1 j j.2 k k.2
          have e2 : X j k ≠ 1 := fun e => hn ((hX j k).2 e)
          omega
      have snd (P : Problem) (hP : P.Valid) (w : List BSym) (recs : List (Fin 28 → ℕ))
          (hA : ∃ a, recs.head? = some a ∧ ASpec a) (hZ : ∃ z, recs.getLast? = some z ∧ ZSpec z)
          (hC : recs.IsChain CSpec) (hR : ∀ a ∈ recs, ∀ b ∈ recs, RSpec P a b)
          (hw : w = encNats ((recs.filter (fun r => r 4 = 1)).map (fun r => r 3))) : w ∈ P.language := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique B2_nodup_aux b3_flt b3_congr b3_ofFn b3_len mem_keys keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec
        classical
        obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ recs, x 5 = n := by
          obtain ⟨a, ha, -⟩ := hA
          have ha' : a ∈ recs := List.mem_of_mem_head? ha
          exact ⟨a 5, fun x hx => (hR x hx a ha').1.1.1⟩
        have hj : ∀ i : Fin 28, (∀ x ∈ recs, ∀ y ∈ recs, x 1 = y 1 → x i = y i) →
            ∃ M : ℕ → ℕ, ∀ x ∈ recs, x i = M (x 1) := by
          intro i hi
          refine ⟨fun j => if h : ∃ r ∈ recs, r 1 = j then h.choose i else 0, fun x hx => ?_⟩
          have h : ∃ r ∈ recs, r 1 = x 1 := ⟨x, hx, rfl⟩
          simp only [dif_pos h]
          exact hi x hx _ h.choose_spec.1 h.choose_spec.2.symm
        obtain ⟨M, hM⟩ := hj 9 (fun x hx y hy h => ((hR x hx y hy).1.2.1 h).1)
        obtain ⟨L, hL⟩ := hj 10 (fun x hx y hy h => ((hR x hx y hy).1.2.1 h).2.1)
        have hkeys : recs.map keyOf = keys n M L :=
          chain_keys recs n M L (fun x hx => ⟨hn x hx, hM x hx, hL x hx⟩) hA hZ hC
        have hnd : (recs.map keyOf).Nodup := hkeys ▸ keys_nodup n M L
        have hinj : ∀ x ∈ recs, ∀ y ∈ recs, keyOf x = keyOf y → x = y := fun x hx y hy h =>
          List.inj_on_of_nodup_map hnd hx hy h
        obtain ⟨f, hf⟩ : ∃ f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ), ∀ x ∈ recs, f (keyOf x) = x := by
          refine ⟨fun k => if h : ∃ r ∈ recs, keyOf r = k then h.choose else fun _ => 0, fun x hx => ?_⟩
          have h : ∃ r ∈ recs, keyOf r = keyOf x := ⟨x, hx, rfl⟩
          simp only [dif_pos h]
          exact hinj _ h.choose_spec.1 _ hx h.choose_spec.2
        have hmem : ∀ k ∈ keys n M L, ∃ x ∈ recs, keyOf x = k := by
          intro k hk
          rw [← hkeys] at hk
          exact List.mem_map.1 hk
        have hrecs : (keys n M L).map f = recs := by
          rw [← hkeys, List.map_map]
          exact (List.map_congr_left (g := id) (fun x hx => hf x hx)).trans (List.map_id recs)
        obtain ⟨m, Ys, Ya, Gt, L', Rel, Wt, D, B, Cc, Rank, Pos, Asg, VV, Mch, Pr, St, X, hNH, h4, e0, e1, e3, e4, e6, e7,
            e10, e12, e13, e14, e15⟩ := sound_NH P n M L f
          (by
            intro k hk
            obtain ⟨x, hx, rfl⟩ := hmem k hk
            rw [hf x hx]
            exact ⟨rfl, hn x hx, hM x hx, hL x hx⟩)
          (by
            intro a ha b hb
            obtain ⟨x, hx, rfl⟩ := hmem a ha
            obtain ⟨y, hy, rfl⟩ := hmem b hb
            rw [hf x hx, hf y hy]
            exact hR x hx y hy)
        obtain ⟨I, y, hm, hs, hd, hMe, hl⟩ := sound_inst P n m Ys Ya Gt M L' Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X hNH hP
        refine ⟨hP, n, m, I, y, hm, hs, hd, hMe, ?_⟩
        rw [hw, ← keys_nums P I y Ys Ya M L Rel Wt D Mch Pr X hl (fun k => f k 3) e0 e1 e3 e4 e6 e7 e10 e12 e13 e14 e15]
        congr 1
        rw [← hrecs, List.filter_map, List.map_map]
        congr 1
        apply List.filter_congr
        intro k hk
        simp only [Function.comp, h4 k hk]
        cases gKey (decide (P.criterion = .lmax)) k <;> simp
      have F2_len (xs : List ℕ) : xs.length ≤ (encNats xs).length := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd
        induction xs with
        | nil => simp
        | cons a t ih =>
          have : encNats (a :: t) = encNat a ++ encNats t := rfl
          rw [this, List.length_append, List.length_cons]
          have : 1 ≤ (encNat a).length := by simp [encNat]
          omega
      have F2_sum (xs : List ℕ) : xs.sum + 1 ≤ 2 ^ (encNats xs).length := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len
        induction xs with
        | nil => simp [encNats]
        | cons a t ih =>
          have : encNats (a :: t) = encNat a ++ encNats t := rfl
          rw [this, List.length_append, List.sum_cons]
          have h1 : (encNat a).length = Nat.size a + 1 := by simp [encNat, Nat.size_eq_bits_len]
          have h2 : a < 2 ^ Nat.size a := Nat.lt_size_self a
          rw [h1, pow_add, pow_succ]
          have h3 : 1 ≤ 2 ^ (encNats t).length := Nat.one_le_two_pow
          nlinarith
      have F2_code_sum {n m : ℕ} (I : Instance n m) (k : Criterion) (y : Bound k) :
          n + m + ∑ j, I.shop.release j + ∑ j, ((I.shop.ops j).map Prod.snd).sum + ∑ j, I.weight j + ∑ j, I.due j
            + (thresholdNumbers k y).sum ≤ (instanceNumbers I k y).sum := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst F2_len F2_sum
        have h1 : ∀ l : List (Fin m × ℕ), (l.map Prod.snd).sum ≤ ((l.map fun e => [e.1.val, e.2]).flatten).sum := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih => simp at ih ⊢; omega
        have h2 : ∑ j, ((I.shop.ops j).map Prod.snd).sum ≤ ∑ j, (((I.shop.ops j).map fun e => [e.1.val, e.2]).flatten).sum :=
          Finset.sum_le_sum fun j _ => h1 _
        simp only [instanceNumbers, SchedComplexity.Shops.ShopInstance.code, List.dropLast_concat, List.sum_append,
          List.sum_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.sum_cons, List.sum_nil] at h2 ⊢
        simp only [Finset.sum_add_distrib]
        omega
      have F2_code_len {n m : ℕ} (I : Instance n m) (k : Criterion) (y : Bound k) :
          2 + n + ∑ j, (I.shop.ops j).length ≤ (instanceNumbers I k y).length := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len F2_sum F2_code_sum
        have h1 : ∀ l : List (Fin m × ℕ), l.length ≤ ((l.map fun e => [e.1.val, e.2]).flatten).length := by
          intro l
          induction l with
          | nil => simp
          | cons a t ih => simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
        have h2 : ∑ j, (I.shop.ops j).length ≤ ∑ j, (((I.shop.ops j).map fun e => [e.1.val, e.2]).flatten).length :=
          Finset.sum_le_sum fun j _ => h1 _
        simp only [instanceNumbers, SchedComplexity.Shops.ShopInstance.code, List.dropLast_concat, List.length_append,
          List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def, List.length_cons, List.length_nil] at h2 ⊢
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        omega
      have F2_trunc (P : Problem) (n m Ys Ya Gt : ℕ) (M M' L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (e : ∀ j < n, M' j = M j)
          (h : NH P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X) :
          NH P n m Ys Ya Gt M' L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len F2_sum F2_code_sum F2_code_len
        unfold NH at h ⊢
        have e1 : ∀ Q : ℕ → ℕ → Prop, (∀ j < n, Q j (M' j)) ↔ (∀ j < n, Q j (M j)) := fun Q =>
          ⟨fun H j hj => by rw [← e j hj]; exact H j hj, fun H j hj => by rw [e j hj]; exact H j hj⟩
        obtain ⟨⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15⟩,⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12⟩,c,d⟩ := h
        refine ⟨⟨a1,a2,?_,?_,?_,?_,a7,a8,a9,a10,a11,a12,?_,?_,a15⟩,⟨?_,?_,b3,?_,?_,?_,?_,?_,?_,b10,?_,b12⟩,c,d⟩
        · intro j hj; rw [e j hj]; exact a3 j hj
        · intro hm j hj; rw [e j hj]; exact a4 hm j hj
        · intro hm hs j hj; rw [e j hj]; exact a5 hm hs j hj
        · intro hm hs j hj; rw [e j hj]; exact a6 hm hs j hj
        · intro b hb j hj; rw [e j hj]; exact a13 b hb j hj
        · intro b hb j hj; rw [e j hj]; exact a14 b hb j hj
        · intro j hj; rw [e j hj]; exact b1 j hj
        · intro j hj; rw [e j hj]; exact b2 j hj
        · intro hs j hj r hr j' hj' r' hr'
          rw [e j hj] at hr; rw [e j' hj'] at hr'; exact b4 hs j hj r hr j' hj' r' hr'
        · intro hs j hj r hr j' hj' r' hr'
          rw [e j hj] at hr; rw [e j' hj'] at hr'; exact b5 hs j hj r hr j' hj' r' hr'
        · intro j hj k hk hx; rw [e k hk]; exact b6 j hj k hk hx
        · intro j hj; rw [e j hj]; exact b7 j hj
        · intro j hj; rw [e j hj]; exact b8 j hj
        · intro hs j hj; rw [e j hj]; exact b9 hs j hj
        · intro hs j hj r hr j' hj' r' hr'
          rw [e j hj] at hr; rw [e j' hj'] at hr'; exact b11 hs j hj r hr j' hj' r' hr'
      have F2_pow (l : ℕ) (hl : 2 ≤ l) : 20 * (l + 1 + 1) ^ 2 + 20 ≤ l ^ 30 + 30 ∧ 3 * (l + 1) + 2 < l ^ 30 + 30 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len F2_sum F2_code_sum F2_code_len F2_trunc
        have h1 : 2 ^ 28 ≤ l ^ 28 := Nat.pow_le_pow_left hl 28
        have h2 : l ^ 30 = l ^ 28 * (l * l) := by ring
        have h3 : 2 ^ 28 * (l * l) ≤ l ^ 30 := by rw [h2]; exact Nat.mul_le_mul_right _ h1
        norm_num at h3
        constructor <;> nlinarith
      have F2_ite (p : Prop) [Decidable p] (a b C : ℕ) (ha : a ≤ C) (hb : b ≤ C) : (if p then a else b) ≤ C := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len F2_sum F2_code_sum F2_code_len F2_trunc F2_pow
        by_cases h : p
        · rw [if_pos h]; exact ha
        · rw [if_neg h]; exact hb
      have F2_cons (k C a : ℕ) (v : Fin k → ℕ) (ha : a ≤ C) (hv : ∀ i, v i ≤ C) : ∀ i : Fin (k + 1), (Matrix.vecCons a v) i ≤ C := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len F2_sum F2_code_sum F2_code_len F2_trunc F2_pow F2_ite
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact ha
        · exact hv j
      have F2_bound (lm : Bool) (n m Ys Ya Gt l N E : ℕ) (M L Rel Wt D B Cc Rank Pos Asg VV : ℕ → ℕ) (Mch Pr St X : ℕ → ℕ → ℕ)
          (hlN : l + 1 ≤ N) (hN : N = 2 ^ l) (hl : 2 ≤ l) (hE : 3 * l + 2 < E)
          (hn : n ≤ l) (hm : m ≤ N) (hYs : Ys ≤ N) (hYa : Ya ≤ N) (hGt : Gt ≤ N) (hM : ∀ j, M j ≤ l) (hL : ∀ j, L j ≤ l)
          (hj : ∀ j, Rel j ≤ N ∧ Wt j ≤ N ∧ D j ≤ N ∧ B j ≤ 2 * N ∧ Cc j ≤ 2 * N ∧ Rank j ≤ N ∧ Pos j ≤ N ∧ Asg j ≤ N ∧
                VV j ≤ 2 * N + 1 ∧ ∀ r, Mch j r ≤ N ∧ Pr j r ≤ N ∧ St j r ≤ 2 * N ∧ X j r ≤ 1)
          (key : (ℕ × ℕ × ℕ)) (hK : key.1 ≤ 18) (hJ : key.2.1 ≤ n) (hT : key.2.2 ≤ l) (i : Fin 28) :
          fOf lm n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X key i < 2 ^ E := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last keys_chain B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len mem_keys keys_nums keys_length K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 complete_R k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched complete_NH S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst snd F2_len F2_sum F2_code_sum F2_code_len F2_trunc F2_pow
        have h0 : 2 ^ (3 * l + 2) < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) hE
        have h1 : 2 ^ (3 * l + 2) = 4 * (N * N * N) := by rw [hN]; ring
        rw [h1] at h0
        refine lt_of_le_of_lt ?_ h0
        obtain ⟨K, J, T⟩ := key
        simp only at hK hJ hT
        obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, jr⟩ := hj J
        obtain ⟨r1, r2, r3, r4⟩ := jr T
        have N3 : 3 ≤ N := by omega
        have NN : 9 * N ≤ N * N * N := by nlinarith [Nat.mul_le_mul N3 N3]
        have hT2 : 2 ^ T ≤ N := by rw [hN]; exact Nat.pow_le_pow_right (by norm_num) hT
        have hMJ := hM J
        have hLJ := hL J
        have p23 : ∑ r ∈ Finset.range T, Pr J r ≤ 4 * (N * N * N) := by
          have : ∑ r ∈ Finset.range T, Pr J r ≤ ∑ r ∈ Finset.range T, N := Finset.sum_le_sum fun r _ => (jr r).2.1
          simp at this
          have h5 : T * N ≤ N * N := Nat.mul_le_mul_right _ (by omega)
          have q1 : N * N * 3 ≤ N * N * N := Nat.mul_le_mul_left (N * N) N3
          omega
        have p24 : Wt J / 2 ^ T ≤ 4 * (N * N * N) := by
          have := Nat.div_le_self (Wt J) (2 ^ T); omega
        have p25 : VV J * 2 ^ T ≤ 4 * (N * N * N) := by
          have h5 : VV J * 2 ^ T ≤ (2 * N + 1) * N := Nat.mul_le_mul j9 hT2
          have q1 : N * N * 3 ≤ N * N * N := Nat.mul_le_mul_left (N * N) N3
          have q2 : 3 * N ≤ N * N := Nat.mul_le_mul_right N N3
          have q3 : (2 * N + 1) * N = 2 * (N * N) + N := by ring
          rw [q3] at h5
          refine h5.trans ?_
          omega
        have p26 : (∑ j ∈ Finset.range J, Wt j * VV j) + (Wt J % 2 ^ T) * VV J ≤ 4 * (N * N * N) := by
          have e1 : ∑ j ∈ Finset.range J, Wt j * VV j ≤ ∑ j ∈ Finset.range J, N * (2 * N + 1) :=
            Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hj j).2.1 (hj j).2.2.2.2.2.2.2.2.1
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at e1
          have e2 : (Wt J % 2 ^ T) * VV J ≤ N * (2 * N + 1) :=
            Nat.mul_le_mul ((Nat.mod_le _ _).trans j2) j9
          have e3 : (J + 1) * (N * (2 * N + 1)) ≤ N * (N * (2 * N + 1)) := Nat.mul_le_mul_right _ (by omega)
          have q1 : N * N * 3 ≤ N * N * N := Nat.mul_le_mul_left (N * N) N3
          have q4 : N * (N * (2 * N + 1)) = 2 * (N * N * N) + N * N := by ring
          have e4 : N * (N * (2 * N + 1)) ≤ 4 * (N * N * N) := by rw [q4]; omega
          have e5 : (J + 1) * (N * (2 * N + 1)) = J * (N * (2 * N + 1)) + N * (2 * N + 1) := Nat.succ_mul _ _
          rw [e5] at e3
          exact (Nat.add_le_add e1 e2).trans (e3.trans e4)
        have aux : ∀ v : ℕ, v ≤ 18 ∨ v ≤ 2 * N + 1 → v ≤ 4 * (N * N * N) := by
          intro v hv; omega
        have p3 : (if K = 0 then n else if K = 1 then m else if K = 3 then Rel J else if K = 4 then M J else
            if K = 6 then Mch J T else if K = 7 then Pr J T else if K = 10 then X J T else if K = 12 then Wt J else
            if K = 13 then D J else if K = 14 then Ys else if K = 15 then Ya else 0) ≤ 2 * N + 1 := by
          clear * - F2_ite hlN hn hm hYs hYa hMJ j1 j2 j3 r1 r2 r4
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          refine F2_ite _ _ _ _ (by omega) ?_
          omega
        have p4 : (if gKey lm (K, J, T) then 1 else 0) ≤ 18 := F2_ite _ _ _ _ (by norm_num) (by norm_num)
        first | delta fOf | unfold fOf
        dsimp only
        revert i
        refine F2_cons _ _ _ _ (aux _ (Or.inl hK)) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr p3)) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inl p4)) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        refine F2_cons _ _ _ _ p23 ?_
        refine F2_cons _ _ _ _ p24 ?_
        refine F2_cons _ _ _ _ p25 ?_
        refine F2_cons _ _ _ _ p26 ?_
        refine F2_cons _ _ _ _ (aux _ (Or.inr (by omega))) ?_
        exact fun i => i.elim0
      have cmp (P : Problem) (w : List BSym) (hw : w ∈ P.language) : w ∈ MasterLang (F := 28) 4 3 ASpec ZSpec CSpec (RSpec P) 30 := by
        clear sweepP_pass_cons sweepP_pass_len sweepP_run_add sweepP_run_halt sweepP_step_right sweepP_step_left sweepP_machine sweepP_right sweepP_left sweepP_iter sweepP_bound sweep_P passRes_cons passRes_nil swStep_inl swStep_iter_inr swStep_iter_succ SD_inter SD_regular SD_match A3_pass_nil A3_pass_aux A3_pass_cons A3_pass_append A3_pass_comp A3_pre A3_fmt A3_R_row A3_row0 A3_R_inert A3_R_tail A3_L_row A3_L_inert A3_U_row A3_U_rows A3_sw A3_step_L A3_step_U A3_step_R_nil A3_step_R_cons A3_step_R_init A3_inner A3_inr A3_len A3A_map A3A_get A3_outer A3_sem A3_iota_rows A3_iota_pre A3_fmt_rows A3_fmt_pre A3_parse A3_bound A3_M_le A3_run SD_pairs colVal_tail bitsum_le foldl_range_tail lin_dfa Lin2_comb Lin2_not Lin2_and Lin2_or Lin2_imp Lin2_const Lin2_le Lin2_eq LinF_fst LinF_snd LinF_const LinF_add compress_chain compress_step compress_gen compress SD_rows SD_len SD_emit rend_w run_one lin_one lin_flag out_dfa fold_and fold_first fold_last colVal_range le_fmax poly_bound pair_dfa emit_rows master Lin2_natle Lin2_nateq LinF_natadd LinF_natconst Lin2_ball Lin2_fixed Lin2_param CSpec_lin ASpec_lin ZSpec_lin R0_lin R1_lin R2_lin R3_lin RSpec_lin B2_loop B2_sigma B2_transfer B2_last B2_det B2_unique chain_keys B2_nodup_aux keys_nodup b3_flt b3_congr b3_ofFn b3_len K1_proj K1_mem K1_trace K1_R0 K1_R1 K1_R2 K1_R3 k2_ext k2_ext2 k2_rank k2_prec k2_realize k2_crit k2_sched S1_mem S1_v S1_job S1_glob S1_op S1_ps S1_tr S1_acc S1_N1 S1_N2 S1_N3 S1_flag sound_NH S2_inst S2_acyc S2_thr S2_order S2_compl_le S2_chain S2_value S2_core S2_prec sound_inst F2_ite F2_cons
        obtain ⟨-, n, m, I, y, hm, hs, hd, hMe, hwe⟩ := hw
        obtain ⟨Ys, Ya, Gt, M0, L, Rel, Wt, D, B, Cc, Rank, Pos, Asg, VV, Mch, Pr, St, X, hNH0, hLk0, hYs, hb⟩ :=
          complete_NH P I y hm hs hd hMe
        obtain ⟨hGt, hb⟩ := hb _ rfl
        have hlen := F2_len (instanceNumbers I P.criterion y)
        have hsum := F2_sum (instanceNumbers I P.criterion y)
        have hcl := F2_code_len I P.criterion y
        have hcs := F2_code_sum I P.criterion y
        rw [← hwe] at hlen hsum
        have hth : Ya ≤ (thresholdNumbers P.criterion y).sum := by
          rw [hLk0.2.2.2.2, List.sum_append]; simp
        obtain ⟨M, hMdef⟩ : ∃ M : ℕ → ℕ, ∀ j, M j = if j < n then M0 j else 0 := ⟨_, fun _ => rfl⟩
        have e : ∀ j < n, M j = M0 j := fun j hj => by rw [hMdef, if_pos hj]
        have hNH := F2_trunc P n m Ys Ya Gt M0 M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X e hNH0
        have hLk : Link P I y Ys Ya M Rel Wt D Mch Pr X := by
          refine ⟨fun j => ?_, hLk0.2⟩
          rw [e j.1 j.2]; exact hLk0.1 j
        have hMb : ∀ j, M j ≤ w.length := by
          intro j
          by_cases hj : j < n
          · rw [e j hj, (hLk0.1 ⟨j, hj⟩).1]
            have : (I.shop.ops ⟨j, hj⟩).length ≤ ∑ j, (I.shop.ops j).length :=
              Finset.single_le_sum (f := fun j => (I.shop.ops j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
            omega
          · rw [hMdef, if_neg hj]; omega
        obtain ⟨s, hsd⟩ : ∃ s, s = n + m + Ys + Ya + ∑ j, I.shop.release j + ∑ j, ((I.shop.ops j).map Prod.snd).sum + ∑ j, I.weight j + ∑ j, I.due j := ⟨_, rfl⟩
        rw [← hsd] at hb
        obtain ⟨l, hl⟩ : ∃ l, l = w.length + 1 := ⟨_, rfl⟩
        obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ l := ⟨_, rfl⟩
        have hNw : N = 2 * 2 ^ w.length := by rw [hN, hl, pow_succ, mul_comm]
        have hsN : s + 1 ≤ N := by omega
        have hlN : l + 1 ≤ N := by rw [hN]; exact Nat.lt_two_pow_self
        have hLb : ∀ j, L j ≤ l := by
          intro j
          rw [(hb j).1, Nat.size_le, ← hN]
          have := (hb j).2.2.1
          omega
        have hMl : ∀ j, M j ≤ l := fun j => by have := hMb j; omega
        have h2 : 2 ≤ w.length := by omega
        have hnl : n ≤ l := by omega
        obtain ⟨hp1, hp2⟩ := F2_pow w.length h2
        rw [← hl] at hp1 hp2
        obtain ⟨f, hf⟩ : ∃ f : (ℕ × ℕ × ℕ) → (Fin 28 → ℕ), f = fOf (decide (P.criterion = .lmax)) n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X := ⟨_, rfl⟩
        have hch := keys_chain f n M L (by
          rintro ⟨K, J, T⟩ -
          rw [hf]
          exact ⟨rfl, rfl, rfl, rfl⟩)
        refine ⟨h2, (keys n M L).map f, ?_, ?_, hch.2.1, hch.2.2, hch.1, ?_, ?_⟩
        · rw [List.length_map]
          exact (keys_length n M L l hnl (fun j _ => hMl j) (fun j _ => hLb j)).trans hp1
        · intro r hr i
          obtain ⟨⟨K, J, T⟩, hk, rfl⟩ := List.mem_map.mp hr
          rw [mem_keys] at hk
          have hMJ := hMl J
          have hLJ := hLb J
          rw [hf]
          refine F2_bound _ n m Ys Ya Gt l N _ M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X hlN hN (by omega) hp2 hnl
            (by omega) (by omega) (by omega) (by omega) hMl hLb ?_ (K, J, T) ?_ ?_ ?_ i
          · intro j
            obtain ⟨-, j1, j2, j3, j4, j5, j6, j7, j8, j9, jr⟩ := hb j
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun r => ?_⟩
            obtain ⟨r1, r2, r3, r4⟩ := jr r
            exact ⟨by omega, by omega, by omega, r4⟩
          · clear * - hk
            show K ≤ 18
            rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
          · clear * - hk
            show J ≤ n
            rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
          · clear * - hk hMJ hLJ hnl
            show T ≤ l
            rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
        · intro a ha b hb'
          obtain ⟨ka, hka, rfl⟩ := List.mem_map.mp ha
          obtain ⟨kb, hkb, rfl⟩ := List.mem_map.mp hb'
          rw [hf]
          exact complete_R P n m Ys Ya Gt M L Rel Wt D B Cc Rank Pos Asg VV Mch Pr St X hNH ka hka kb hkb
        · rw [hwe, ← keys_nums P I y Ys Ya M L Rel Wt D Mch Pr X hLk (fun k => f k 3)
            (by rw [hf]; rfl) (by rw [hf]; rfl) (by intros; rw [hf]; rfl) (by intros; rw [hf]; rfl)
            (by intros; rw [hf]; rfl) (by intros; rw [hf]; rfl) (by intros; rw [hf]; rfl)
            (by intros; rw [hf]; rfl) (by intros; rw [hf]; rfl) (by rw [hf]; rfl) (by rw [hf]; rfl),
            List.filter_map, List.map_map]
          congr 1
          show _ = List.map (fun k => f k 3) _
          congr 1
          apply List.filter_congr
          rintro ⟨K, J, T⟩ -
          have h4 : f (K, J, T) 4 = if gKey (decide (P.criterion = .lmax)) (K, J, T) then 1 else 0 := by rw [hf]; rfl
          simp only [Function.comp, h4]
          cases gKey (decide (P.criterion = .lmax)) (K, J, T) <;> simp
      have h : P.language = MasterLang (F := 28) 4 3 ASpec ZSpec CSpec (RSpec P) 30 := by
        ext w
        constructor
        · exact cmp P w
        · rintro ⟨_, recs, _, _, hA, hZ, hC, hR, hw⟩
          exact snd P hP w recs hA hZ hC hR hw
      rw [h]
      refine master 4 3 ASpec ZSpec CSpec (RSpec P) ASpec_lin ZSpec_lin CSpec_lin (RSpec_lin P) 30 ?_
      rintro w _ ⟨recs, hA, hZ, hC, hR, hw⟩
      exact cmp P w (snd P hP w recs hA hZ hC hR hw)
