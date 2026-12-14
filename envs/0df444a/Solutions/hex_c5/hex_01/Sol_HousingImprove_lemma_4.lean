-- Prove2me | solution 1 for HousingImprove.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T18:47:28.761626+00:00
-- url     : https://prove2.me/submissions/98d38b3a-178c-4650-a7e1-c52516ae797c

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg
import Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec
import Theorems.hex_ff.hex_34.Thm_HousingImprove_hmAdvance_spec
import Theorems.hex_f5.hex_b4.Thm_HousingImprove_hmMain_init_spec
import Theorems.hex_91.hex_8e.Thm_HousingImprove_ttc_core
import Theorems.hex_6d.hex_f4.Thm_HousingImprove_ttc_linear_time
import Theorems.hex_4f.hex_9d.Thm_HousingImprove_step_invariants
import Theorems.hex_91.hex_5f.Thm_HousingImprove_proposition_2
import Theorems.hex_96.hex_be.Thm_HousingImprove_p_not_irrelevant

open HousingImprove

namespace Lemma4Proof

/-! ### Part 1: `Prog`, `Array`, `ShiftInv`, and `Tilde` primitives -/

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run'_eq_fst {α : Type} (p : Prog α) (c : ℕ) : p.run' c = (p.run c).1 := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_tick (k c : ℕ) : (tick k).run c = ((), c + k) := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_alloc {α : Type} (k : ℕ) (v : α) (c : ℕ) :
    (alloc k v).run c = (Array.replicate k v, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_push {α : Type} (A : Array α) (v : α) (c : ℕ) :
    (push A v).run c = (A.push v, c + 1) := rfl
lemma run_pop {α : Type} (A : Array α) (c : ℕ) :
    (pop A).run c = ((A.back?, A.pop), c + 1) := rfl

lemma forL_ind_aux {α β : Type} (l : List α) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    ∀ suf pre b c, pre ++ suf = l → P pre suf b c →
      P l [] ((forL suf b f).run c).1 ((forL suf b f).run c).2
  | [], pre, b, c, hpre, hP => by
    simp only [List.append_nil] at hpre; subst hpre; exact hP
  | a :: suf, pre, b, c, hpre, hP => by
    have h1 := hstep pre a suf b c hpre hP
    have hpre' : (pre ++ [a]) ++ suf = l := by simp [List.append_assoc, hpre]
    have hrun : (forL (a :: suf) b f).run c =
        (forL suf ((f b a).run (c + 1)).1 f).run ((f b a).run (c + 1)).2 := rfl
    rw [hrun]
    exact forL_ind_aux l f P hstep suf (pre ++ [a]) _ _ hpre' h1

lemma forL_ind {α β : Type} (l : List α) (b : β) (c : ℕ) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hinit : P [] l b c)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    P l [] ((forL l b f).run c).1 ((forL l b f).run c).2 :=
  forL_ind_aux l f P hstep l [] b c rfl hinit

lemma whileF_ind {α : Type} (P : ℕ → α → ℕ → Prop) (Q : α → ℕ → Prop)
    (body : α → Prog (Option α))
    (hstep : ∀ m s c, P m s c →
      match (body s).run (c + 1) with
      | (none, c') => Q s c'
      | (some s', c') => ∃ m' < m, P m' s' c') :
    ∀ fuel m s c, m < fuel → P m s c →
      Q ((whileF fuel s body).run c).1 ((whileF fuel s body).run c).2
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, m, s, c, hlt, hP => by
    rw [whileF, run_bind, run_tick, run_bind]
    have h := hstep m s c hP
    cases hb : (body s).run (c + 1) with
    | mk opt c' =>
      rw [hb] at h
      cases opt with
      | none => simp only [run_pure]; exact h
      | some s' =>
        obtain ⟨m', hm', hP'⟩ := h
        exact whileF_ind P Q body hstep fuel m' s' c' (by omega) hP'

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds]

lemma getD_eq_of_lt {α : Type} (A : Array α) (i : ℕ) (hi : i < A.size) (d1 d2 : α) :
    A.getD i d1 = A.getD i d2 := by
  simp [Array.getD, hi]

lemma getD_mem_toList {α : Type} (A : Array α) (i : ℕ) (d : α) (hi : i < A.size) :
    A.getD i d ∈ A.toList := by
  simp only [Array.getD, hi, ↓reduceDIte]
  exact Array.getElem_mem_toList hi

lemma back?_none_iff {α : Type} (A : Array α) : A.back? = none ↔ A.toList = [] := by
  cases A with | mk l => simp [Array.back?]

lemma back?_some_toList {α : Type} (A : Array α) (x : α) (h : A.back? = some x) :
    A.toList = A.pop.toList ++ [x] := by
  cases A with
  | mk l =>
    cases l using List.reverseRecOn with
    | nil => simp [Array.back?] at h
    | append_singleton l' y =>
      simp only [Array.back?, List.size_toArray, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, Array.getElem?_eq_getElem (by simp : l'.length < (l' ++ [y]).length),
        Option.some.injEq] at h
      have hy : y = x := by simpa using h
      subst hy; simp [Array.pop]

lemma pop_size_of_back?_some {α : Type} (A : Array α) (x : α) (h : A.back? = some x) :
    A.pop.size + 1 = A.size := by
  have htl := back?_some_toList A x h
  have := congrArg List.length htl
  simp only [Array.length_toList, List.length_append, List.length_singleton] at this
  omega

/-! ### Shift-invariance of `ttcCore` -/

def ShiftInv {α : Type} (p : Prog α) : Prop :=
  ∀ c, p.run c = ((p.run 0).1, (p.run 0).2 + c)

lemma shiftInv_pure {α : Type} (a : α) : ShiftInv (pure a : Prog α) := fun c => by
  rw [run_pure, run_pure]; simp
lemma shiftInv_tick (k : ℕ) : ShiftInv (tick k) := fun c => by simp [run_tick, Nat.add_comm]
lemma shiftInv_opn {α : Type} (k : ℕ) (a : α) : ShiftInv (opn k a) := fun c => by simp [run_opn, Nat.add_comm]
lemma shiftInv_alloc {α : Type} (k : ℕ) (v : α) : ShiftInv (alloc k v) := fun c => by simp [run_alloc, Nat.add_comm]
lemma shiftInv_rd {α : Type} (A : Array α) (i : ℕ) (d : α) : ShiftInv (rd A i d) := fun c => by simp [run_rd, Nat.add_comm]
lemma shiftInv_wr {α : Type} (A : Array α) (i : ℕ) (v : α) : ShiftInv (wr A i v) := fun c => by simp [run_wr, Nat.add_comm]
lemma shiftInv_push {α : Type} (A : Array α) (v : α) : ShiftInv (push A v) := fun c => by simp [run_push, Nat.add_comm]
lemma shiftInv_pop {α : Type} (A : Array α) : ShiftInv (pop A) := fun c => by simp [run_pop, Nat.add_comm]
lemma shiftInv_pushAt {α : Type} (A : Array (Array α)) (i : ℕ) (v : α) : ShiftInv (pushAt A i v) := by
  intro c
  have h1 : (pushAt A i v).run c = (A.modify i (fun a => a.push v), c + 1) := rfl
  have h0 : (pushAt A i v).run 0 = (A.modify i (fun a => a.push v), 1) := rfl
  rw [h1, h0]; exact Prod.ext rfl (by omega)

lemma shiftInv_bind {α β : Type} {p : Prog α} {f : α → Prog β}
    (hp : ShiftInv p) (hf : ∀ a, ShiftInv (f a)) : ShiftInv (p >>= f) := by
  intro c
  rw [run_bind, hp c, run_bind]
  have h1 := hf (p.run 0).1 ((p.run 0).2 + c)
  have h2 := hf (p.run 0).1 (p.run 0).2
  rw [h1, h2]; exact Prod.ext rfl (by omega)

lemma shiftInv_forL {α β : Type} (l : List α) (f : β → α → Prog β)
    (hf : ∀ b a, ShiftInv (f b a)) : ∀ b, ShiftInv (forL l b f) := by
  induction l with
  | nil => intro b; exact shiftInv_pure b
  | cons a l ih =>
    intro b
    exact shiftInv_bind (shiftInv_tick 1) fun _ => shiftInv_bind (hf b a) fun b' => ih b'

lemma shiftInv_whileF {α : Type} (fuel : ℕ) (body : α → Prog (Option α))
    (hb : ∀ s, ShiftInv (body s)) : ∀ s, ShiftInv (whileF fuel s body) := by
  induction fuel with
  | zero => intro s; exact shiftInv_pure s
  | succ fuel ih =>
    intro s
    exact shiftInv_bind (shiftInv_tick 1) fun _ =>
      shiftInv_bind (hb s) fun
        | none => shiftInv_pure s
        | some s' => ih s'

lemma shiftInv_lengthP {α : Type} (l : List α) : ShiftInv (lengthP l) :=
  shiftInv_forL l _ (fun _ _ => shiftInv_opn 1 _) 0

lemma shiftInv_ttcSettle (F : Flat) (fuel : ℕ) (st : TTCSt) : ShiftInv (ttcSettle F fuel st) := by
  unfold ttcSettle
  refine shiftInv_whileF fuel _ (fun st => shiftInv_bind (shiftInv_pop _) fun (top, work) => ?_) st
  cases top with
  | none => exact shiftInv_pure none
  | some v =>
    refine shiftInv_bind (shiftInv_rd _ _ _) fun h => shiftInv_bind (shiftInv_rd _ _ _) fun pr => ?_
    split_ifs
    · exact shiftInv_bind (shiftInv_rd _ _ _) fun a =>
        shiftInv_bind (shiftInv_pushAt _ _ _) fun Ust =>
        shiftInv_bind (shiftInv_pushAt _ _ _) fun occ => shiftInv_pure _
    · refine shiftInv_bind (shiftInv_rd _ _ _) fun ins =>
        shiftInv_bind (shiftInv_forL ins.toList _ (fun (cnt, work) w =>
          shiftInv_bind (shiftInv_rd _ _ _) fun c => shiftInv_bind (shiftInv_wr _ _ _) fun cnt => ?_) _)
        fun _ => shiftInv_pure _
      split_ifs
      · exact shiftInv_bind (shiftInv_push _ _) fun _ => shiftInv_pure _
      · exact shiftInv_opn 1 _

lemma shiftInv_ttcRemove (F : Flat) (fuel : ℕ) (st : TTCSt) (b : ℕ) : ShiftInv (ttcRemove F fuel st b) := by
  unfold ttcRemove
  refine shiftInv_bind (shiftInv_wr _ _ _) fun present =>
    shiftInv_bind (shiftInv_rd _ _ _) fun os =>
    shiftInv_bind (shiftInv_forL os.toList _ (fun (cnt, work) v =>
      shiftInv_bind (shiftInv_rd _ _ _) fun a => shiftInv_bind (shiftInv_rd _ _ _) fun pa => ?_) _)
    fun _ => shiftInv_ttcSettle F fuel _
  split_ifs
  · refine shiftInv_bind (shiftInv_rd _ _ _) fun ins =>
      shiftInv_forL ins.toList _ (fun (cnt, work) w =>
        shiftInv_bind (shiftInv_rd _ _ _) fun c => shiftInv_bind (shiftInv_wr _ _ _) fun cnt => ?_) _
    split_ifs
    · exact shiftInv_bind (shiftInv_push _ _) fun _ => shiftInv_pure _
    · exact shiftInv_opn 1 _
  · exact shiftInv_opn 1 _

lemma shiftInv_ttcCore (n : ℕ) (F : Flat) (fuel : ℕ) (inW : Array Bool) : ShiftInv (ttcCore n F fuel inW) := by
  unfold ttcCore
  refine shiftInv_bind (shiftInv_alloc _ _) fun _ =>
    shiftInv_bind (shiftInv_alloc _ _) fun _ =>
    shiftInv_bind (shiftInv_alloc _ _) fun _ =>
    shiftInv_bind (shiftInv_forL _ _ (fun st a =>
      shiftInv_bind (shiftInv_rd _ _ _) fun w => ?_) _) fun st =>
    shiftInv_bind (shiftInv_alloc _ _) fun _ =>
    shiftInv_bind (shiftInv_alloc _ _) fun _ =>
    shiftInv_bind (shiftInv_whileF fuel _ (fun S => ?_) _) fun _ => shiftInv_pure _
  · split_ifs
    · refine shiftInv_bind (shiftInv_rd _ _ _) fun o =>
        shiftInv_bind (shiftInv_rd _ _ _) fun o' =>
        shiftInv_bind (shiftInv_forL _ _ (fun st i =>
          shiftInv_bind (shiftInv_rd _ _ _) fun outs =>
          shiftInv_bind (shiftInv_lengthP _) fun k =>
          shiftInv_bind (shiftInv_wr _ _ _) fun cnt => ?_) _) fun st =>
        shiftInv_ttcSettle F fuel st
      split_ifs
      · exact shiftInv_bind (shiftInv_push _ _) fun _ => shiftInv_pure _
      · exact shiftInv_opn 1 _
    · exact shiftInv_opn 1 _
  · cases S.path.back? with
    | none =>
      refine shiftInv_bind (shiftInv_whileF fuel _ (fun ptr => ?_) _) fun ptr => ?_
      · split_ifs
        · refine shiftInv_bind (shiftInv_rd _ _ _) fun pr => ?_
          split_ifs
          · exact shiftInv_pure none
          · exact shiftInv_opn 1 _
        · exact shiftInv_opn 1 none
      · split_ifs
        · exact shiftInv_bind (shiftInv_push _ _) fun _ => shiftInv_bind (shiftInv_wr _ _ _) fun _ => shiftInv_pure _
        · exact shiftInv_pure none
    | some cur =>
      refine shiftInv_bind (shiftInv_tick 1) fun _ =>
        shiftInv_bind (shiftInv_rd _ _ _) fun stk0 =>
        shiftInv_bind (shiftInv_whileF fuel _ (fun stk => ?_) _) fun stk =>
        shiftInv_bind (shiftInv_wr _ _ _) fun Ust => ?_
      · cases stk.back? with
        | none => exact shiftInv_opn 1 none
        | some v =>
          refine shiftInv_bind (shiftInv_rd _ _ _) fun h => shiftInv_bind (shiftInv_rd _ _ _) fun pr => ?_
          split_ifs
          · exact shiftInv_pure none
          · exact shiftInv_bind (shiftInv_pop _) fun _ => shiftInv_pure _
      · cases stk.back? with
        | none => exact shiftInv_pure none
        | some v =>
          refine shiftInv_bind (shiftInv_rd _ _ _) fun next =>
            shiftInv_bind (shiftInv_wr _ _ _) fun nxt =>
            shiftInv_bind (shiftInv_rd _ _ _) fun onp => ?_
          split_ifs
          · refine shiftInv_bind (shiftInv_whileF fuel _ (fun (path, onPath, st, done) => ?_) _) fun _ => shiftInv_pure _
            dsimp only
            split_ifs
            · exact shiftInv_pure none
            · refine shiftInv_bind (shiftInv_pop _) fun (top, path) => ?_
              cases top with
              | none => exact shiftInv_pure none
              | some x =>
                exact shiftInv_bind (shiftInv_wr _ _ _) fun _ =>
                  shiftInv_bind (shiftInv_ttcRemove F fuel _ _) fun _ => shiftInv_pure _
          · exact shiftInv_bind (shiftInv_push _ _) fun _ => shiftInv_bind (shiftInv_wr _ _ _) fun _ => shiftInv_pure _

/-! ### Part 2: `Tilde` encoding, `ValidFlat`, `HMInv`, and potentials -/

lemma Qset_isQChoice {n : ℕ} (H H' : Market (Fin n)) (X : Equiv.Perm (Fin n)) (p : Fin n) :
    IsQChoice H H' X p (Qset H' X p) :=
  ⟨fun _ hap _ hlt => ⟨hap, hlt⟩, Set.Subset.rfl⟩

def enc {n : ℕ} {Q : Set (Fin n)} : Tilde Q → ℕ :=
  Sum.elim Fin.val (fun q => n + q.1.val)

lemma enc_lt {n : ℕ} {Q : Set (Fin n)} (x : Tilde Q) : enc x < 2 * n := by
  cases x with
  | inl a => simp only [enc, Sum.elim_inl]; omega
  | inr q => simp only [enc, Sum.elim_inr]; have := q.1.isLt; omega

lemma enc_inj {n : ℕ} {Q : Set (Fin n)} : Function.Injective (@enc n Q) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (Fin.ext h)
    | inr q => simp only [enc, Sum.elim_inl, Sum.elim_inr] at h; omega
  | inr q1 =>
    cases y with
    | inl b => simp only [enc, Sum.elim_inl, Sum.elim_inr] at h; omega
    | inr q2 =>
      simp only [enc, Sum.elim_inr] at h
      exact congrArg Sum.inr (Subtype.ext (Fin.ext (by omega)))

lemma no_aug_to_dummy {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (a : Tilde (Qset H' X p)) (q : {q : Fin n // q ∈ Qset H' X p}) :
    ¬ s.Aug H' p a (.inr q) := by
  intro haug
  obtain ⟨ha_al, _, hacc, hcond⟩ := haug
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, hV_sub, _⟩ := step_invariants H H' p X hX hH _ hQ s hs
  have hta : tildeAcc H' p (Qset H' X p) a (.inr q) := by
    by_contra hna
    have ha_self : tildeAcc H' p (Qset H' X p) a a := by
      cases a with
      | inl x => exact ⟨(H'.isStrictOrder x).irrefl x, fun ⟨hxQ, hxp⟩ => hxQ.1 hxp⟩
      | inr x => rfl
    exact hacc (Or.inr ⟨hna, ha_self⟩)
  cases a with
  | inr q' =>
    have hqq : q' = q := hta
    subst hqq
    rcases hcond with ⟨_, hne⟩ | ⟨c, hYc, hlt⟩
    · exact hne rfl
    · rcases hlt with ⟨_, _, _, h2⟩ | ⟨hnc, _⟩
      · cases h2
      · exact hnc (by
          have h1 := (hsub.1 (.inr q') c hYc).2.2
          by_contra hnc'
          exact h1 (Or.inr ⟨hnc', rfl⟩))
  | inl b =>
    have hbq : q.1 = b := hta
    subst hbq
    rcases hcond with ⟨hbV, _⟩ | ⟨c, hYb, hlt⟩
    · obtain ⟨_, heq⟩ := hV_sub hbV; cases heq
    · have hinit_Y : (hmInit X (Qset H' X p)).Y (.inl q.1) = some (.inr q) := by
        simp [hmInit, q.2]
      have hprop := proposition_2 H H' p X hX hH _ hQ (hmInit X (Qset H' X p)) s
        Relation.ReflTransGen.refl hs (.inl q.1) ha_al (.inr q) c hinit_Y hYb
      rcases hprop with rfl | hlt2
      · exact ((tildeMarket H' p (Qset H' X p)).isStrictOrder (.inl q.1)).irrefl _ hlt
      · exact ((tildeMarket H' p (Qset H' X p)).isStrictOrder (.inl q.1)).irrefl _
          (((tildeMarket H' p (Qset H' X p)).isStrictOrder (.inl q.1)).trans _ _ _ hlt hlt2)

lemma update_ne {α β : Type*} {inst : DecidableEq α} (f : α → β) {a x : α} (v : β) (h : x ≠ a) :
    @Function.update α (fun _ => β) inst f a v x = f x := by
  simp [Function.update, h]

lemma dummy_Y_ne_self {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (q : {q : Fin n // q ∈ Qset H' X p}) :
    s.Y (.inr q) ≠ some (.inr q) := by
  induction hs with
  | refl => simp [hmInit]
  | tail hreach hstep ih =>
    cases hstep with
    | step2a a u _ _ _ haug _ _ =>
      intro heq
      by_cases ha : a = .inr q
      · subst ha
        simp only [Function.update_self, Option.some.injEq] at heq
        subst heq
        exact no_aug_to_dummy hX hH hreach (.inr q) q haug
      · dsimp only at heq; rw [update_ne _ _ (Ne.symm ha)] at heq
        exact ih heq
    | step2b a u _ _ haug _ =>
      intro heq
      by_cases ha : a = .inr q
      · subst ha
        simp only [Function.update_self, Option.some.injEq] at heq
        subst heq
        exact no_aug_to_dummy hX hH hreach (.inr q) q haug
      · dsimp only at heq; rw [update_ne _ _ (Ne.symm ha)] at heq
        exact ih heq
    | step3 u _ _ _ _ _ _ =>
      intro heq
      by_cases hu : u = .inr q
      · subst hu; simp only [Function.update_self] at heq; cases heq
      · dsimp only at heq; rw [update_ne _ _ (Ne.symm hu)] at heq; exact ih heq

lemma sub_sources_eq_sinks_of_subset {M : Type} [Fintype M] [DecidableEq M]
    {H : Market M} {W : Set M} {Y : M → Option M} [DecidablePred (· ∈ W)]
    (hsub : IsSubAllocation H W Y) (hUV : subSources W Y ⊆ subSinks W Y) :
    subSources W Y = subSinks W Y := by
  classical
  let Wf : Finset M := Finset.univ.filter (· ∈ W)
  let Uf : Finset M := Finset.univ.filter (· ∈ subSources W Y)
  let Vf : Finset M := Finset.univ.filter (· ∈ subSinks W Y)
  have hUsub : Uf ⊆ Vf := fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hUV (Finset.mem_filter.mp hx).2⟩
  have hU_W : Uf ⊆ Wf := fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have hV_W : Vf ⊆ Wf := fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩
  have hcard_eq : (Wf \ Vf).card = (Wf \ Uf).card := by
    apply Finset.card_bij (fun a ha =>
      have haW : a ∈ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
      have haV : a ∉ subSinks W Y := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (Y a).get (Option.isSome_iff_ne_none.mpr fun h => haV ⟨haW, h⟩))
    · intro a ha
      have haW : a ∈ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
      have haV : a ∉ subSinks W Y := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hsome : (Y a).isSome := Option.isSome_iff_ne_none.mpr fun h => haV ⟨haW, h⟩
      set b := (Y a).get hsome
      have hYa : Y a = some b := (Option.some_get hsome).symm
      rw [Finset.mem_sdiff]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub.1 a b hYa).2.1⟩,
        fun hbU => (Finset.mem_filter.mp hbU).2.2 a hYa⟩
    · intro a1 ha1 a2 ha2 heq
      have h1 := Option.some_get (Option.isSome_iff_ne_none.mpr fun h =>
        (Finset.mem_sdiff.mp ha1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha1).1).2, h⟩))
      have h2 := Option.some_get (Option.isSome_iff_ne_none.mpr fun h =>
        (Finset.mem_sdiff.mp ha2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha2).1).2, h⟩))
      exact hsub.2 a1 a2 _ h1.symm (heq ▸ h2.symm)
    · intro b hb
      have hbW : b ∈ W := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2
      have hbU : b ∉ subSources W Y := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hex : ∃ a, Y a = some b := by by_contra h; push Not at h; exact hbU ⟨hbW, h⟩
      obtain ⟨a, hYa⟩ := hex
      refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsub.1 a b hYa).1⟩,
        fun haV => by have := (Finset.mem_filter.mp haV).2.2; rw [hYa] at this; cases this⟩, ?_⟩
      simp [hYa]
  have h1 := Finset.card_sdiff_of_subset hU_W
  have h2 := Finset.card_sdiff_of_subset hV_W
  have hU_le : Uf.card ≤ Wf.card := Finset.card_le_card hU_W
  have hV_le : Vf.card ≤ Wf.card := Finset.card_le_card hV_W
  have hUV_card : Uf.card = Vf.card := by omega
  have hUV_fin : Uf = Vf := Finset.eq_of_subset_of_card_le hUsub (le_of_eq hUV_card.symm)
  ext x; have hx := Finset.ext_iff.mp hUV_fin x; simpa [Uf, Vf] using hx

structure ValidFlat {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (F : Flat) : Prop where
  off_size : F.off.size = n + 1
  gid_size : F.gid.size = F.M
  own_size : F.own.size = F.M
  upF_size : F.upF.size = F.M
  dnF_size : F.dnF.size = F.M
  off_zero : F.off.getD 0 0 = 0
  off_n : F.off.getD n 0 = F.M
  off_step : ∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length
  node_spec : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
    let v := F.off.getD a.val 0 + i
    v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = ((I.verts a)[i]).val
  upF_nodup : ∀ v < F.M, (F.upF.getD v #[]).toList.Nodup
  dnF_nodup : ∀ v < F.M, (F.dnF.getD v #[]).toList.Nodup
  upF_spec : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) (w : ℕ),
    w ∈ (F.upF.getD (F.off.getD a.val 0 + i) #[]).toList ↔
      ∃ (j : ℕ) (hj : j < (I.verts a).length),
        w = F.off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]
  dnF_iff : ∀ v < F.M, ∀ w,
    v ∈ (F.dnF.getD w #[]).toList ↔ w < F.M ∧ w ∈ (F.upF.getD v #[]).toList
  dnF_lt : ∀ w < F.M, ∀ v ∈ (F.dnF.getD w #[]).toList, v < F.M
  size_eq : F.M + ∑ v : Fin F.M, (F.upF.getD v.val #[]).size = I.size
  dnF_sum_eq : ∑ v : Fin F.M, (F.dnF.getD v.val #[]).size =
    ∑ v : Fin F.M, (F.upF.getD v.val #[]).size

lemma validFlat_of_preprocess {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (c : ℕ)
    (hI : Represents I H) :
    let res := (preprocess I).run c
    res.1 = ((preprocess I).run 0).1 ∧ res.2 ≤ c + 20 * I.size + 1 ∧ ValidFlat H I res.1 := by
  have h := preprocess_spec n H I c hI
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h with ⟨_, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

lemma node_decomp {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) :
    ∃ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
      v = F.off.getD a.val 0 + i ∧
      F.own.getD v 0 = a.val ∧
      F.gid.getD v 0 = ((I.verts a)[i]).val := by
  have aux : ∀ k ≤ n, v < F.off.getD k 0 →
      ∃ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
        v = F.off.getD a.val 0 + i := by
    intro k hk
    induction k with
    | zero => rw [hF.off_zero]; omega
    | succ k ih =>
      intro hv'
      by_cases hlt : v < F.off.getD k 0
      · exact ih (by omega) hlt
      · have hstep := hF.off_step ⟨k, by omega⟩
        dsimp only at hstep
        refine ⟨⟨k, by omega⟩, v - F.off.getD k 0, by omega, by dsimp only; omega⟩
  obtain ⟨a, i, hi, hv_eq⟩ := aux n le_rfl (by rw [hF.off_n]; exact hv)
  have hsp := hF.node_spec a i hi
  rw [← hv_eq] at hsp
  exact ⟨a, i, hi, hv_eq, hsp.2.1, hsp.2.2⟩

lemma node_own_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.own.getD v 0 < n := by
  obtain ⟨a, _, _, _, hown, _⟩ := node_decomp hF hv; rw [hown]; exact a.isLt

lemma node_gid_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.gid.getD v 0 < n := by
  obtain ⟨a, i, hi, _, _, hgid⟩ := node_decomp hF hv; rw [hgid]; exact ((I.verts a)[i]).isLt

lemma exists_node_of_acc {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a b : Fin n) (hacc : H.Acceptable a b) :
    ∃ v < F.M, F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = b.val := by
  have hmem : b ∈ I.verts a := ((hI a).2.1 b).mpr hacc
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hsp := hF.node_spec a i hi
  exact ⟨F.off.getD a.val 0 + i, hsp.1, hsp.2.1, by rw [hsp.2.2, hget]⟩

lemma card_le_M {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) : n ≤ F.M := by
  have hsum : ∀ k ≤ n, k ≤ F.off.getD k 0 := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      have h1 := ih (by omega)
      have hstep := hF.off_step ⟨k, by omega⟩
      dsimp only at hstep
      have hacc : H.Acceptable ⟨k, by omega⟩ ⟨k, by omega⟩ := (H.isStrictOrder _).irrefl _
      have hmem : (⟨k, by omega⟩ : Fin n) ∈ I.verts ⟨k, by omega⟩ := ((hI _).2.1 _).mpr hacc
      have hpos : 0 < (I.verts ⟨k, by omega⟩).length := List.length_pos_of_mem hmem
      omega
  have := hsum n le_rfl; rw [hF.off_n] at this; exact this

lemma imp_props {N : Type*} {p : N} {H H' : Market N} (hH : IsPImprovement p H H') :
    H'.lt p = H.lt p ∧
    (∀ a b c, b ≠ p → c ≠ p → (H'.lt a b c ↔ H.lt a b c)) ∧
    (∀ a b, H.lt a b p → H'.lt a b p) ∧
    (∀ a b, H'.lt a p b → H.lt a p b) := by
  obtain ⟨qs, hqs⟩ := hH
  induction qs generalizing H with
  | nil =>
    cases hqs
    exact ⟨rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ h => h, fun _ _ h => h⟩
  | cons q qs ih =>
    obtain ⟨H1, ⟨hqp, hother, hne, hltp, hplt⟩, hrest⟩ := hqs
    obtain ⟨hp1, hne1, hltp1, hplt1⟩ := ih hrest
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp1, hother p (Ne.symm hqp)]
    · intro a b c hbp hcp
      rw [hne1 a b c hbp hcp]
      by_cases haq : a = q
      · subst haq; exact hne b c hbp hcp
      · rw [hother a haq]
    · intro a b h
      apply hltp1
      by_cases haq : a = q
      · subst haq; exact hltp b h
      · rw [hother a haq]; exact h
    · intro a b h
      have h1 := hplt1 a b h
      by_cases haq : a = q
      · subst haq; exact hplt b h1
      · rw [hother a haq] at h1; exact h1

lemma imp_acc_ne_p {N : Type*} {p : N} {H H' : Market N} (hH : IsPImprovement p H H')
    (a b : N) (hbp : b ≠ p) : H'.Acceptable a b ↔ H.Acceptable a b := by
  obtain ⟨hp, hne, _, _⟩ := imp_props hH
  by_cases hap : a = p
  · subst hap; simp [Market.Acceptable, hp]
  · simp [Market.Acceptable, hne a b a hbp hap]

lemma not_lt_p_of_Y {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (a : Fin n) (hap : a ≠ p) (ha_al : Sum.inl a ∉ s.R)
    (y : Tilde (Qset H' X p)) (hYa : s.Y (.inl a) = some y) :
    ¬ H'.lt a (tildeIota p y) p := by
  have hQ := Qset_isQChoice H H' X p
  by_cases haQ : a ∈ Qset H' X p
  · have hinit : (hmInit X (Qset H' X p)).Y (.inl a) = some (.inr ⟨a, haQ⟩) := by simp [hmInit, haQ]
    have hprop := proposition_2 H H' p X hX hH _ hQ (hmInit X (Qset H' X p)) s
      Relation.ReflTransGen.refl hs (.inl a) ha_al (.inr ⟨a, haQ⟩) y hinit hYa
    rcases hprop with rfl | hlt
    · exact (H'.isStrictOrder a).irrefl p
    · intro hlt2
      have h1 : H'.lt a p (tildeIota p y) := by
        rcases hlt with ⟨_, _, hrel⟩ | ⟨hna, _⟩
        · exact hrel
        · exact absurd rfl hna
      exact (H'.isStrictOrder a).irrefl p ((H'.isStrictOrder a).trans _ _ _ h1 hlt2)
  · have hinit : (hmInit X (Qset H' X p)).Y (.inl a) = some (.inl (X a)) := by simp [hmInit, haQ]
    have hprop := proposition_2 H H' p X hX hH _ hQ (hmInit X (Qset H' X p)) s
      Relation.ReflTransGen.refl hs (.inl a) ha_al (.inl (X a)) y hinit hYa
    intro hlt2
    apply haQ; refine ⟨hap, ?_⟩
    rcases hprop with rfl | hlt
    · exact hlt2
    · have h1 : H'.lt a (X a) (tildeIota p y) := by
        rcases hlt with ⟨_, _, hrel⟩ | ⟨hna, _⟩
        · exact hrel
        · exfalso; apply hna
          refine ⟨?_, fun ⟨h, _⟩ => haQ h⟩
          have haccH : H.Acceptable a (X a) := hX.1 a
          by_cases hxp : X a = p
          · rw [hxp]; intro hpa; exact haccH (hxp ▸ (imp_props hH).2.2.2 a a hpa)
          · exact (imp_acc_ne_p hH a (X a) hxp).mpr haccH
      exact (H'.isStrictOrder a).trans _ _ _ h1 hlt2

lemma real_Y_some {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (a : Fin n) (ha_al : Sum.inl a ∉ s.R) :
    ∃ y, s.Y (.inl a) = some y := by
  have hQ := Qset_isQChoice H H' X p
  have ⟨_, hV_sub, _⟩ := step_invariants H H' p X hX hH _ hQ s hs
  cases h : s.Y (.inl a) with
  | some y => exact ⟨y, rfl⟩
  | none =>
    have hv : Sum.inl a ∈ s.V := ⟨ha_al, h⟩
    obtain ⟨_, heq⟩ := hV_sub hv; cases heq

lemma real_aug_iff {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (a b : Fin n) (ha_al : Sum.inl a ∉ s.R) (hb_al : Sum.inl b ∉ s.R)
    (y : Tilde (Qset H' X p)) (hYa : s.Y (.inl a) = some y) :
    s.Aug H' p (.inl a) (.inl b) ↔ H'.lt a (tildeIota p y) b := by
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, hV_sub, _⟩ := step_invariants H H' p X hX hH _ hQ s hs
  have hy_acc : tildeAcc H' p (Qset H' X p) (.inl a) y := by
    have := (hsub.1 (.inl a) y hYa).2.2
    by_contra hna
    have hself : tildeAcc H' p (Qset H' X p) (.inl a) (.inl a) :=
      ⟨(H'.isStrictOrder a).irrefl a, fun ⟨haQ, hap⟩ => haQ.1 hap⟩
    exact this (Or.inr ⟨hna, hself⟩)
  constructor
  · rintro ⟨_, _, _, hcond⟩
    rcases hcond with ⟨haV, _⟩ | ⟨c, hYc, hlt⟩
    · obtain ⟨_, heq⟩ := hV_sub haV; cases heq
    · rw [hYa] at hYc; cases hYc
      rcases hlt with ⟨_, _, hrel⟩ | ⟨hna, _⟩
      · exact hrel
      · exact absurd hy_acc hna
  · intro hlt
    have hbp : a ∈ Qset H' X p → b ≠ p := fun haQ hbp =>
      not_lt_p_of_Y hX hH hs a haQ.1 ha_al y hYa (hbp ▸ hlt)
    have hb_acc : H'.Acceptable a b := by
      intro hba
      have hya : H'.lt a (tildeIota p y) a := (H'.isStrictOrder a).trans _ _ _ hlt hba
      cases y with
      | inl c => exact hy_acc.1 hya
      | inr q =>
        rcases q with ⟨q, hq⟩; dsimp only [tildeAcc, tildeIota] at hy_acc hya
        subst hy_acc
        have hxa : H'.lt q (X q) q := (H'.isStrictOrder q).trans _ _ _ hq.2 hya
        have hxp : X q ≠ p := fun h => (H'.isStrictOrder q).irrefl p (h ▸ hq.2)
        have hxaH : H.lt q (X q) q := ((imp_props hH).2.1 q (X q) q hxp hq.1).mp hxa
        exact hX.1 q hxaH
    have hb_tacc : tildeAcc H' p (Qset H' X p) (.inl a) (.inl b) :=
      ⟨hb_acc, fun ⟨haQ, hbp'⟩ => hbp haQ hbp'⟩
    refine ⟨ha_al, hb_al, ?_, Or.inr ⟨y, hYa, Or.inl ⟨hy_acc, hb_tacc, hlt⟩⟩⟩
    rintro (⟨_, _, hrel⟩ | ⟨hna, _⟩)
    · exact hb_acc hrel
    · exact hna hb_tacc

lemma dummy_aug_iff {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (q : {q : Fin n // q ∈ Qset H' X p}) (b : Fin n)
    (hq_al : Sum.inr q ∉ s.R) (hb_al : Sum.inl b ∉ s.R) :
    s.Aug H' p (.inr q) (.inl b) ↔ b = p ∧ s.Y (.inr q) = none := by
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, _, _⟩ := step_invariants H H' p X hX hH _ hQ s hs
  constructor
  · rintro ⟨_, _, hacc, hcond⟩
    have hbp : b = p := by
      by_contra hne; exact hacc (Or.inr ⟨hne, rfl⟩)
    refine ⟨hbp, ?_⟩
    rcases hcond with ⟨⟨_, hYq⟩, _⟩ | ⟨c, hYc, hlt⟩
    · exact hYq
    · exfalso
      have hc_acc : tildeAcc H' p (Qset H' X p) (.inr q) c := by
        have := (hsub.1 (.inr q) c hYc).2.2
        by_contra hna; exact this (Or.inr ⟨hna, rfl⟩)
      rcases hlt with ⟨_, _, h1, _⟩ | ⟨hna, _⟩
      · subst h1; exact dummy_Y_ne_self hX hH hs q hYc
      · exact hna hc_acc
  · rintro ⟨rfl, hYq⟩
    refine ⟨hq_al, hb_al, ?_, Or.inl ⟨⟨hq_al, hYq⟩, fun h => by cases h⟩⟩
    rintro (⟨_, _, h1, _⟩ | ⟨hna, _⟩)
    · cases h1
    · exact hna rfl

lemma hmStep_aug_mono {n : ℕ} {H H' : Market (Fin n)} {p : Fin n} {X : Equiv.Perm (Fin n)}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s s' : HMState (Qset H' X p)} (hs : HMReachable H' X p (Qset H' X p) s)
    (hstep : HMStep H' p (Qset H' X p) s s') (z x : Tilde (Qset H' X p)) :
    s'.Aug H' p z x → s.Aug H' p z x := by
  intro haug'
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, hV_sub, _⟩ := step_invariants H H' p X hX hH _ hQ s hs
  cases hstep with
  | step2a a u u' _ _ haug_au haV hYa =>
    obtain ⟨hz_al, hx_al, hacc, hcond⟩ := haug'
    by_cases hza : z = a
    · subst z
      rcases hcond with ⟨⟨_, hYa'⟩, _⟩ | ⟨c, hYc', hlt'⟩
      · simp at hYa'
      · simp only [Function.update_self, Option.some.injEq] at hYc'
        subst hYc'
        obtain ⟨_, _, _, hcond_au⟩ := haug_au
        rcases hcond_au with ⟨hV, _⟩ | ⟨c0, hYc0, hlt_au⟩
        · exact absurd hV haV
        · rw [hYa] at hYc0; cases hYc0
          exact ⟨hz_al, hx_al, hacc, Or.inr ⟨u', hYa, ((tildeMarket H' p _).isStrictOrder a).trans _ _ _ hlt_au hlt'⟩⟩
    · refine ⟨hz_al, hx_al, hacc, ?_⟩
      rcases hcond with ⟨⟨h1, h2⟩, hne⟩ | ⟨c, hYc', hlt'⟩
      · dsimp only at h2; rw [update_ne _ _ hza] at h2
        exact Or.inl ⟨⟨h1, h2⟩, hne⟩
      · dsimp only at hYc'; rw [update_ne _ _ hza] at hYc'
        exact Or.inr ⟨c, hYc', hlt'⟩
  | step2b a u _ _ haug_au haV =>
    obtain ⟨hz_al, hx_al, hacc, hcond⟩ := haug'
    by_cases hza : z = a
    · subst z
      obtain ⟨q, rfl⟩ := hV_sub haV
      rcases hcond with ⟨⟨_, hYq'⟩, _⟩ | ⟨c, hYc', hlt'⟩
      · simp at hYq'
      · simp only [Function.update_self, Option.some.injEq] at hYc'
        subst hYc'
        have hu_p : u = .inl p := by
          cases u with
          | inr q' => exact absurd haug_au (no_aug_to_dummy hX hH hs (.inr q) q')
          | inl b => exact congrArg Sum.inl ((dummy_aug_iff hX hH hs q b haug_au.1 haug_au.2.1).mp haug_au).1
        subst hu_p
        rcases hlt' with ⟨_, _, h1, _⟩ | ⟨hna, _⟩
        · cases h1
        · exact absurd rfl hna
    · refine ⟨hz_al, hx_al, hacc, ?_⟩
      rcases hcond with ⟨⟨h1, h2⟩, hne⟩ | ⟨c, hYc', hlt'⟩
      · dsimp only at h2; rw [update_ne _ _ hza] at h2
        exact Or.inl ⟨⟨h1, h2⟩, hne⟩
      · dsimp only at hYc'; rw [update_ne _ _ hza] at hYc'
        exact Or.inr ⟨c, hYc', hlt'⟩
  | step3 u u' _ _ _ _ _ =>
    obtain ⟨hz_al, hx_al, hacc, hcond⟩ := haug'
    have hzu : z ≠ u := fun h => hz_al (by subst h; exact Set.mem_insert _ _)
    have hz_al0 : z ∉ s.R := fun h => hz_al (Set.mem_insert_of_mem _ h)
    have hx_al0 : x ∉ s.R := fun h => hx_al (Set.mem_insert_of_mem _ h)
    refine ⟨hz_al0, hx_al0, hacc, ?_⟩
    rcases hcond with ⟨⟨_, h2⟩, hne⟩ | ⟨c, hYc', hlt'⟩
    · dsimp only at h2; rw [update_ne _ _ hzu] at h2
      exact Or.inl ⟨⟨hz_al0, h2⟩, hne⟩
    · dsimp only at hYc'; rw [update_ne _ _ hzu] at hYc'
      exact Or.inr ⟨c, hYc', hlt'⟩

structure HMInv {n : ℕ} (H H' : Market (Fin n)) (I : HassePres n) (p : Fin n)
    (X : Equiv.Perm (Fin n)) (F : Flat) (s : HMState (Qset H' X p)) (S : HMSt) : Prop where
  reach : HMReachable H' X p (Qset H' X p) s
  inQ_size : S.inQ.size = n
  Y_size : S.Y.size = 2 * n
  Yin_size : S.Yin.size = 2 * n
  R_size : S.R.size = 2 * n
  inReg_size : S.inReg.size = F.M
  cnt_size : S.cnt.size = F.M
  rootN_size : S.rootN.size = n
  vroot_size : S.vroot.size = n
  inL_size : S.inL.size = n
  inP_size : S.inP.size = n
  inQ_iff : ∀ a : Fin n, S.inQ.getD a.val false = true ↔ a ∈ Qset H' X p
  R_real : ∀ a : Fin n, S.R.getD a.val true = true ↔ Sum.inl a ∈ s.R
  R_dummy : ∀ a : Fin n, S.R.getD (n + a.val) true = true ↔
    ∀ h : a ∈ Qset H' X p, Sum.inr ⟨a, h⟩ ∈ s.R
  Y_spec : ∀ x : Tilde (Qset H' X p),
    S.Y.getD (enc x) none = (s.Y x).map enc
  Y_unused : ∀ a : Fin n, a ∉ Qset H' X p → S.Y.getD (n + a.val) none = none
  Yin_spec : ∀ y : Tilde (Qset H' X p),
    (∀ x, S.Yin.getD (enc y) none = some (enc x) ↔ s.Y x = some y) ∧
    (S.Yin.getD (enc y) none = none ↔ ∀ x, s.Y x ≠ some y)
  root_spec : ∀ a : Fin n, Sum.inl a ∉ s.R →
    ∃ y, s.Y (.inl a) = some y ∧
    ((S.rootN.getD a.val none = none ∧ tildeIota p y = p ∧
      (S.vroot.getD a.val #[]).toList.Nodup ∧
      (∀ v ∈ (S.vroot.getD a.val #[]).toList,
        v < F.M ∧ F.own.getD v 0 = a.val ∧ S.inReg.getD v false = true)) ∨
     (∃ r < F.M, S.rootN.getD a.val none = some r ∧
      F.own.getD r 0 = a.val ∧ F.gid.getD r 0 = (tildeIota p y).val ∧
      S.inReg.getD r false = false ∧ (a ≠ p → tildeIota p y ≠ p)))
  reg_iff : ∀ a : Fin n, Sum.inl a ∉ s.R →
    ∀ y, s.Y (.inl a) = some y →
    ∀ v < F.M, F.own.getD v 0 = a.val →
      ∀ b : Fin n, F.gid.getD v 0 = b.val →
        (S.inReg.getD v false = true ↔ H'.lt a (tildeIota p y) b)
  cnt_spec : ∀ a : Fin n, Sum.inl a ∉ s.R →
    ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = true →
      let outs0 := match S.rootN.getD a.val none with
        | none => S.vroot.getD a.val #[]
        | some r => F.upF.getD r #[]
      S.cnt.getD v 0 =
        (if v ∈ outs0.toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => S.inReg.getD u false)).length ∧
      0 < S.cnt.getD v 0
  inL_entry_valid : ∀ u : Fin n, ∀ e ∈ (S.inL.getD u.val #[]).toList,
    (e < F.M ∧ F.gid.getD e 0 = u.val) ∨
    (∃ q : Fin n, q ∈ Qset H' X p ∧ e = F.M + q.val ∧ u = p)
  inL_nodup : ∀ u : Fin n, (S.inL.getD u.val #[]).toList.Nodup
  inP_le : ∀ u : Fin n, S.inP.getD u.val 0 ≤ (S.inL.getD u.val #[]).size
  inL_complete_real : ∀ u : Fin n, ∀ v < F.M, F.gid.getD v 0 = u.val →
    S.inReg.getD v false = true →
    (∃ a : Fin n, F.own.getD v 0 = a.val ∧ Sum.inl a ∉ s.R) →
    ∃ i < (S.inL.getD u.val #[]).size,
      S.inP.getD u.val 0 ≤ i ∧ (S.inL.getD u.val #[]).getD i 0 = v
  inL_complete_dummy : ∀ q : Fin n, (hq : q ∈ Qset H' X p) →
    Sum.inr ⟨q, hq⟩ ∉ s.R → s.Y (.inr ⟨q, hq⟩) = none →
    ∃ i < (S.inL.getD p.val #[]).size,
      S.inP.getD p.val 0 ≤ i ∧ (S.inL.getD p.val #[]).getD i 0 = F.M + q.val
  active_lt : ∀ x ∈ S.active.toList, x < 2 * n
  blocked_lt : ∀ x ∈ S.blocked.toList, x < 2 * n
  sources_covered : ∀ x : Tilde (Qset H' X p), x ∈ s.U → x ∉ s.V →
    enc x ∈ S.active.toList ∨ enc x ∈ S.blocked.toList
  blocked_no_aug : ∀ x : Tilde (Qset H' X p), enc x ∈ S.blocked.toList →
    ∀ a, ¬ s.Aug H' p a x

def aliveReg (F : Flat) (S : HMSt) : ℕ :=
  (Finset.univ.filter (fun v : Fin F.M => S.inReg.getD v.val false = true)).card

def unusedDummy (n : ℕ) (S : HMSt) : ℕ :=
  (Finset.univ.filter (fun q : Fin n =>
    S.R.getD (n + q.val) true = false ∧ S.Y.getD (n + q.val) none = none)).card

def notIrrel (n : ℕ) (S : HMSt) : ℕ :=
  (Finset.univ.filter (fun u : Fin (2 * n) => S.R.getD u.val true = false)).card

def remInL (n : ℕ) (S : HMSt) : ℕ :=
  ∑ u : Fin n, ((S.inL.getD u.val #[]).size - S.inP.getD u.val 0)

def unRooted (n : ℕ) (S : HMSt) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin n => (S.rootN.getD a.val none).isNone),
    (S.vroot.getD a.val #[]).size

def unScannedRoot (n : ℕ) (F : Flat) (S : HMSt) : ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin F.M =>
      S.inReg.getD v.val false = true ∨
      S.rootN.getD (F.own.getD v.val 0) none = some v.val),
    (F.upF.getD v.val #[]).size

def mHM (n : ℕ) (F : Flat) (S : HMSt) : ℕ :=
  3 * aliveReg F S + 3 * unusedDummy n S + 4 * notIrrel n S +
  2 * S.active.size + S.blocked.size

def phiHM (n : ℕ) (F : Flat) (S : HMSt) : ℕ :=
  40 * mHM n F S + 7 * remInL n S + 5 * unRooted n S +
  5 * unScannedRoot n F S + 4 * aliveReg F S

lemma inL_size_le {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat} {s : HMState (Qset H' X p)} {S : HMSt}
    (hinv : HMInv H H' I p X F s S) (u : Fin n) :
    (S.inL.getD u.val #[]).size ≤ F.M + n := by
  have hnd := hinv.inL_nodup u
  have hlen : (S.inL.getD u.val #[]).size = (S.inL.getD u.val #[]).toList.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd]; simp
  rw [hlen]
  have hsub : (S.inL.getD u.val #[]).toList.toFinset ⊆ Finset.range (F.M + n) := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [Finset.mem_range]
    rcases hinv.inL_entry_valid u e he with ⟨hlt, _⟩ | ⟨q, _, rfl, _⟩
    · omega
    · have := q.isLt; omega
  calc _ ≤ (Finset.range (F.M + n)).card := Finset.card_le_card hsub
    _ = F.M + n := Finset.card_range _

/-! ### Part 3: `hmAlive_spec`, `hmScanInL_spec`, and `hmIter_spec` -/

private lemma hmAlive_spec {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hF : ValidFlat H I F) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} {S : HMSt} (hinv : HMInv H H' I p X F s S)
    (u : Fin n) (e c : ℕ) (he : e ∈ (S.inL.getD u.val #[]).toList) :
    let res := (hmAlive n F.M F S e).run c
    res.2 ≤ c + 4 ∧
    (e < F.M →
      ∃ hv : e < F.M, F.gid.getD e 0 = u.val ∧
        let a : Fin n := ⟨F.own.getD e 0, node_own_lt hF hv⟩
        (res.1 = true ↔ S.inReg.getD e false = true ∧ Sum.inl a ∉ s.R) ∧
        (Sum.inl u ∉ s.R → (res.1 = true ↔ s.Aug H' p (.inl a) (.inl u)))) ∧
    (F.M ≤ e →
      ∃ (q : Fin n) (hq : q ∈ Qset H' X p), e = F.M + q.val ∧ u = p ∧
        (res.1 = true ↔ Sum.inr ⟨q, hq⟩ ∉ s.R ∧ s.Y (.inr ⟨q, hq⟩) = none) ∧
        (Sum.inl u ∉ s.R → (res.1 = true ↔ s.Aug H' p (.inr ⟨q, hq⟩) (.inl u)))) := by
  rcases hinv.inL_entry_valid u e he with ⟨he_lt, he_gid⟩ | ⟨q, hqQ, rfl, hup⟩
  · have hrun : (hmAlive n F.M F S e).run c =
        (S.inReg.getD e false && !S.R.getD (F.own.getD e 0) true, c + 4) := by
      simp only [hmAlive, he_lt, ↓reduceIte, run_bind, run_rd, run_opn]
    dsimp only; rw [hrun]; dsimp only
    refine ⟨by omega, fun _ => ?_, fun hge => by omega⟩
    let a : Fin n := ⟨F.own.getD e 0, node_own_lt hF he_lt⟩
    have hiff1 : (S.inReg.getD e false && !S.R.getD a.val true) = true ↔
        S.inReg.getD e false = true ∧ Sum.inl a ∉ s.R := by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
      exact and_congr_right fun _ => not_congr (hinv.R_real a)
    refine ⟨he_lt, he_gid, hiff1, fun hu_al => ?_⟩
    rw [hiff1]
    constructor
    · rintro ⟨her, ha_al⟩
      obtain ⟨y, hYa⟩ := real_Y_some hX hH hinv.reach a ha_al
      have hlt' : H'.lt a (tildeIota p y) u :=
        (hinv.reg_iff a ha_al y hYa e he_lt rfl u he_gid).mp her
      exact (real_aug_iff hX hH hinv.reach a u ha_al hu_al y hYa).mpr hlt'
    · intro haug
      have ha_al : Sum.inl a ∉ s.R := haug.1
      obtain ⟨y, hYa⟩ := real_Y_some hX hH hinv.reach a ha_al
      have hlt' : H'.lt a (tildeIota p y) u :=
        (real_aug_iff hX hH hinv.reach a u ha_al hu_al y hYa).mp haug
      exact ⟨(hinv.reg_iff a ha_al y hYa e he_lt rfl u he_gid).mpr hlt', ha_al⟩
  · subst u
    have hnotlt : ¬ (F.M + q.val < F.M) := by omega
    have hsub : F.M + q.val - F.M = q.val := by omega
    have hrun : (hmAlive n F.M F S (F.M + q.val)).run c =
        ((S.Y.getD (n + q.val) none).isNone && !S.R.getD (n + q.val) true, c + 3) := by
      simp only [hmAlive, hnotlt, ↓reduceIte, hsub, run_bind, run_rd, run_opn]
    dsimp only; rw [hrun]; dsimp only
    refine ⟨by omega, fun hlt => by omega, fun _ => ?_⟩
    have hiff1 : ((S.Y.getD (n + q.val) none).isNone && !S.R.getD (n + q.val) true) = true ↔
        Sum.inr ⟨q, hqQ⟩ ∉ s.R ∧ s.Y (.inr ⟨q, hqQ⟩) = none := by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
      have hRiff : S.R.getD (n + q.val) true ≠ true ↔ ¬ ∀ h : q ∈ Qset H' X p, Sum.inr ⟨q, h⟩ ∈ s.R :=
        not_congr (hinv.R_dummy q)
      have hYq : S.Y.getD (n + q.val) none = (s.Y (.inr ⟨q, hqQ⟩)).map enc :=
        hinv.Y_spec (.inr ⟨q, hqQ⟩)
      rw [hRiff, hYq, Option.isNone_iff_eq_none, Option.map_eq_none_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun hm => h2 (fun _ => hm), h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun hall => h1 (hall hqQ)⟩
    refine ⟨q, hqQ, rfl, rfl, hiff1, fun hp_al => ?_⟩
    rw [hiff1]
    constructor
    · rintro ⟨hq_al, hYq⟩; exact (dummy_aug_iff hX hH hinv.reach ⟨q, hqQ⟩ p hq_al hp_al).mpr ⟨rfl, hYq⟩
    · intro haug
      have hq_al : Sum.inr ⟨q, hqQ⟩ ∉ s.R := haug.1
      exact ⟨hq_al, ((dummy_aug_iff hX hH hinv.reach ⟨q, hqQ⟩ p hq_al hp_al).mp haug).2⟩

private abbrev hmScanBody (n : ℕ) (F : Flat) (S : HMSt) (L : Array ℕ) (k : ℕ) : Prog (Option ℕ) := do
  if k < L.size then
    let e ← rd L k 0
    let al ← hmAlive n F.M F S e
    if al then pure none else opn 1 (some (k + 1))
  else opn 1 none

private lemma hmScanInL_spec {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} {S : HMSt} (hinv : HMInv H H' I p X F s S)
    {fuel : ℕ} (hfuel : F.M + n < fuel)
    (u : Fin n) (hu_al : Sum.inl u ∉ s.R) (c0 : ℕ) :
    let L := S.inL.getD u.val #[]
    let k0 := S.inP.getD u.val 0
    let res := (whileF fuel k0 (hmScanBody n F S L)).run c0
    let k := res.1
    let S1 : HMSt := { S with inP := S.inP.setIfInBounds u.val k }
    k0 ≤ k ∧ k ≤ L.size ∧
    res.2 ≤ c0 + 7 * (k - k0) + 6 ∧
    HMInv H H' I p X F s S1 ∧
    remInL n S1 + (k - k0) = remInL n S ∧
    mHM n F S1 = mHM n F S ∧ unRooted n S1 = unRooted n S ∧
    unScannedRoot n F S1 = unScannedRoot n F S ∧ aliveReg F S1 = aliveReg F S ∧
    (k < L.size → ((hmAlive n F.M F S (L.getD k 0)).run 0).1 = true) ∧
    (k = L.size → ∀ a : Tilde (Qset H' X p), ¬ s.Aug H' p a (.inl u)) := by
  let L := S.inL.getD u.val #[]
  let k0 := S.inP.getD u.val 0
  have hk0_le : k0 ≤ L.size := hinv.inP_le u
  have hL_le : L.size ≤ F.M + n := inL_size_le hinv u
  have hW : let res := (whileF fuel k0 (hmScanBody n F S L)).run c0
      k0 ≤ res.1 ∧ res.1 ≤ L.size ∧ res.2 ≤ c0 + 7 * (res.1 - k0) + 6 ∧
      (∀ i, k0 ≤ i → i < res.1 → ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = false) ∧
      (res.1 < L.size → ((hmAlive n F.M F S (L.getD res.1 0)).run 0).1 = true) := by
    refine whileF_ind
      (fun m k c => k0 ≤ k ∧ k ≤ L.size ∧ m = L.size - k ∧ c ≤ c0 + 7 * (k - k0) ∧
        ∀ i, k0 ≤ i → i < k → ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = false)
      (fun k c => k0 ≤ k ∧ k ≤ L.size ∧ c ≤ c0 + 7 * (k - k0) + 6 ∧
        (∀ i, k0 ≤ i → i < k → ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = false) ∧
        (k < L.size → ((hmAlive n F.M F S (L.getD k 0)).run 0).1 = true))
      (hmScanBody n F S L) ?_ fuel (L.size - k0) k0 c0 (by omega)
      ⟨le_rfl, hk0_le, rfl, by simp, fun _ h1 h2 => by omega⟩
    intro m k c ⟨hk0k, hkle, hm, hc, hdead⟩
    by_cases hlt : k < L.size
    · have he_mem : L.getD k 0 ∈ L.toList := getD_mem_toList L k 0 hlt
      have hal_spec := hmAlive_spec hF hX hH hinv u (L.getD k 0) (c + 2) he_mem
      have hal_spec0 := hmAlive_spec hF hX hH hinv u (L.getD k 0) 0 he_mem
      obtain ⟨al, cal, hal_eq⟩ : ∃ x y, (hmAlive n F.M F S (L.getD k 0)).run (c + 2) = (x, y) := ⟨_, _, rfl⟩
      rw [hal_eq] at hal_spec; dsimp only at hal_spec
      have hcal : cal ≤ c + 2 + 4 := hal_spec.1
      clear hal_spec hal_spec0
      have hal_val : al = ((hmAlive n F.M F S (L.getD k 0)).run 0).1 := by
        rcases hinv.inL_entry_valid u (L.getD k 0) he_mem with ⟨h1, _⟩ | ⟨q, _, h1, _⟩
        · have hA : (hmAlive n F.M F S (L.getD k 0)).run (c + 2) =
              (S.inReg.getD (L.getD k 0) false && !S.R.getD (F.own.getD (L.getD k 0) 0) true, c + 2 + 4) := by
            simp only [hmAlive, h1, ↓reduceIte, run_bind, run_rd, run_opn]
          have hB : (hmAlive n F.M F S (L.getD k 0)).run 0 =
              (S.inReg.getD (L.getD k 0) false && !S.R.getD (F.own.getD (L.getD k 0) 0) true, 4) := by
            simp only [hmAlive, h1, ↓reduceIte, run_bind, run_rd, run_opn]
          rw [hal_eq] at hA; rw [hB]; exact (Prod.mk.inj hA).1
        · have hnl : ¬ (L.getD k 0 < F.M) := by omega
          have hA : (hmAlive n F.M F S (L.getD k 0)).run (c + 2) =
              ((S.Y.getD (n + (L.getD k 0 - F.M)) none).isNone && !S.R.getD (n + (L.getD k 0 - F.M)) true, c + 2 + 3) := by
            simp only [hmAlive, hnl, ↓reduceIte, run_bind, run_rd, run_opn]
          have hB : (hmAlive n F.M F S (L.getD k 0)).run 0 =
              ((S.Y.getD (n + (L.getD k 0 - F.M)) none).isNone && !S.R.getD (n + (L.getD k 0 - F.M)) true, 3) := by
            simp only [hmAlive, hnl, ↓reduceIte, run_bind, run_rd, run_opn]
          rw [hal_eq] at hA; rw [hB]; exact (Prod.mk.inj hA).1
      cases hal_b : al with
      | true =>
        have hstep : (hmScanBody n F S L k).run (c + 1) = (none, cal) := by
          rw [hmScanBody, if_pos hlt, run_bind, run_rd]; dsimp only
          rw [run_bind, show c + 1 + 1 = c + 2 by omega, hal_eq]; dsimp only
          rw [hal_b, if_pos rfl, run_pure]
        rw [hstep]
        exact ⟨hk0k, hkle, by omega, hdead, fun _ => hal_val.symm.trans hal_b⟩
      | false =>
        have hstep : (hmScanBody n F S L k).run (c + 1) = (some (k + 1), cal + 1) := by
          rw [hmScanBody, if_pos hlt, run_bind, run_rd]; dsimp only
          rw [run_bind, show c + 1 + 1 = c + 2 by omega, hal_eq]; dsimp only
          rw [hal_b, if_neg Bool.false_ne_true, run_opn]
        rw [hstep]
        refine ⟨L.size - (k + 1), by omega, by omega, by omega, rfl, by omega, fun i hi1 hi2 => ?_⟩
        by_cases hik : i = k
        · subst hik; exact hal_val.symm.trans hal_b
        · exact hdead i hi1 (by omega)
    · have hstep : (hmScanBody n F S L k).run (c + 1) = (none, c + 2) := by
        rw [hmScanBody, if_neg hlt, run_opn]
      rw [hstep]
      exact ⟨hk0k, hkle, by omega, hdead, fun h => absurd h hlt⟩
  obtain ⟨k, ck, hW_eq⟩ : ∃ x y, (whileF fuel k0 (hmScanBody n F S L)).run c0 = (x, y) := ⟨_, _, rfl⟩
  rw [hW_eq] at hW; dsimp only at hW
  obtain ⟨hk0k, hkle, hck, hdead, halive_k⟩ := hW
  let S1 : HMSt := { S with inP := S.inP.setIfInBounds u.val k }
  have hinP_get : ∀ w : Fin n, S1.inP.getD w.val 0 = if w = u then k else S.inP.getD w.val 0 := by
    intro w; change (S.inP.setIfInBounds u.val k).getD w.val 0 = _
    rw [getD_setIfInBounds]
    by_cases hwu : w = u
    · subst hwu; simp [hinv.inP_size, w.isLt]
    · simp [Fin.val_ne_of_ne hwu, hwu]
  have hinv1 : HMInv H H' I p X F s S1 :=
    { reach := hinv.reach, inQ_size := hinv.inQ_size, Y_size := hinv.Y_size,
      Yin_size := hinv.Yin_size, R_size := hinv.R_size, inReg_size := hinv.inReg_size,
      cnt_size := hinv.cnt_size, rootN_size := hinv.rootN_size, vroot_size := hinv.vroot_size,
      inL_size := hinv.inL_size, inP_size := by simp [S1, hinv.inP_size],
      inQ_iff := hinv.inQ_iff, R_real := hinv.R_real, R_dummy := hinv.R_dummy,
      Y_spec := hinv.Y_spec, Y_unused := hinv.Y_unused, Yin_spec := hinv.Yin_spec,
      root_spec := hinv.root_spec, reg_iff := hinv.reg_iff, cnt_spec := hinv.cnt_spec,
      inL_entry_valid := hinv.inL_entry_valid, inL_nodup := hinv.inL_nodup,
      inP_le := fun w => by
        rw [hinP_get w]; split_ifs with hwu
        · subst hwu; exact hkle
        · exact hinv.inP_le w,
      inL_complete_real := fun w v hv hgv hvr ⟨a, ha_own, ha_al⟩ => by
        obtain ⟨i, hi_sz, hi_ge, hi_eq⟩ := hinv.inL_complete_real w v hv hgv hvr ⟨a, ha_own, ha_al⟩
        refine ⟨i, hi_sz, ?_, hi_eq⟩
        rw [hinP_get w]; split_ifs with hwu
        · subst hwu
          by_contra hlt_ik
          have hmem : L.getD i 0 ∈ L.toList := getD_mem_toList L i 0 hi_sz
          have hsp := (hmAlive_spec hF hX hH hinv w (L.getD i 0) 0 hmem).2.1 (by rw [hi_eq]; exact hv)
          obtain ⟨hv', _, hiff, _⟩ := hsp
          have ha_eq : (⟨F.own.getD (L.getD i 0) 0, node_own_lt hF hv'⟩ : Fin n) = a :=
            Fin.ext (show F.own.getD (L.getD i 0) 0 = a.val by rw [hi_eq]; exact ha_own)
          have ht : ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = true :=
            hiff.mpr ⟨by rw [hi_eq]; exact hvr, by rw [ha_eq]; exact ha_al⟩
          have hf := hdead i hi_ge (by omega)
          rw [ht] at hf; cases hf
        · exact hi_ge,
      inL_complete_dummy := fun q hq hq_al hYq => by
        obtain ⟨i, hi_sz, hi_ge, hi_eq⟩ := hinv.inL_complete_dummy q hq hq_al hYq
        refine ⟨i, hi_sz, ?_, hi_eq⟩
        rw [hinP_get p]; split_ifs with hpu
        · subst hpu
          by_contra hlt_ik
          have hmem : L.getD i 0 ∈ L.toList := getD_mem_toList L i 0 hi_sz
          have hsp := (hmAlive_spec hF hX hH hinv p (L.getD i 0) 0 hmem).2.2 (by rw [hi_eq]; omega)
          obtain ⟨q', hq', hq_eq, _, hiff, _⟩ := hsp
          have hqq : q' = q := Fin.ext (by rw [hi_eq] at hq_eq; omega)
          subst hqq
          have ht : ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = true := hiff.mpr ⟨hq_al, hYq⟩
          have hf := hdead i hi_ge (by omega)
          rw [ht] at hf; cases hf
        · exact hi_ge,
      active_lt := hinv.active_lt, blocked_lt := hinv.blocked_lt,
      sources_covered := hinv.sources_covered, blocked_no_aug := hinv.blocked_no_aug }
  have hrem : remInL n S1 + (k - k0) = remInL n S := by
    unfold remInL
    have hsplit := Finset.add_sum_erase Finset.univ (fun w : Fin n => (S.inL.getD w.val #[]).size - S.inP.getD w.val 0) (Finset.mem_univ u)
    have hsplit1 := Finset.add_sum_erase Finset.univ (fun w : Fin n => (S1.inL.getD w.val #[]).size - S1.inP.getD w.val 0) (Finset.mem_univ u)
    have hrest : ∑ w ∈ Finset.univ.erase u, ((S1.inL.getD w.val #[]).size - S1.inP.getD w.val 0) =
        ∑ w ∈ Finset.univ.erase u, ((S.inL.getD w.val #[]).size - S.inP.getD w.val 0) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      simp only [hinP_get w, hwu, ↓reduceIte]; rfl
    have hu1 : (S1.inL.getD u.val #[]).size - S1.inP.getD u.val 0 = L.size - k := by
      rw [hinP_get u, if_pos rfl]
    rw [hrest] at hsplit1
    dsimp only [L, k0, S1] at hsplit hsplit1 hu1 hk0k hkle ⊢
    omega
  have hno_aug : k = L.size → ∀ a : Tilde (Qset H' X p), ¬ s.Aug H' p a (.inl u) := by
    intro hk_eq a haug
    cases a with
    | inl b =>
      have hb_al : Sum.inl b ∉ s.R := haug.1
      obtain ⟨y, hYb⟩ := real_Y_some hX hH hinv.reach b hb_al
      have hlt' : H'.lt b (tildeIota p y) u := (real_aug_iff hX hH hinv.reach b u hb_al hu_al y hYb).mp haug
      have hu_acc' : H'.Acceptable b u := by
        intro hub
        have := haug.2.2.1
        have hself : tildeAcc H' p (Qset H' X p) (.inl b) (.inl b) :=
          ⟨(H'.isStrictOrder b).irrefl b, fun ⟨hbQ, hbp⟩ => hbQ.1 hbp⟩
        by_cases htacc : tildeAcc H' p (Qset H' X p) (.inl b) (.inl u)
        · exact this (Or.inl ⟨htacc, hself, hub⟩)
        · exact this (Or.inr ⟨htacc, hself⟩)
      have hu_acc : H.Acceptable b u := by
        by_cases hup : u = p
        · subst u
          by_cases hbp : b = p
          · subst b; exact (H.isStrictOrder p).irrefl p
          · exact absurd hlt' (not_lt_p_of_Y hX hH hinv.reach b hbp hb_al y hYb)
        · exact (imp_acc_ne_p hH b u hup).mp hu_acc'
      obtain ⟨v, hv_lt, hv_own, hv_gid⟩ := exists_node_of_acc hI hF b u hu_acc
      have hv_reg : S.inReg.getD v false = true :=
        (hinv.reg_iff b hb_al y hYb v hv_lt hv_own u hv_gid).mpr hlt'
      obtain ⟨i, hi_sz, hi_ge, hi_eq⟩ := hinv.inL_complete_real u v hv_lt hv_gid hv_reg ⟨b, hv_own, hb_al⟩
      have hmem : L.getD i 0 ∈ L.toList := getD_mem_toList L i 0 hi_sz
      have hsp := (hmAlive_spec hF hX hH hinv u (L.getD i 0) 0 hmem).2.1 (by rw [hi_eq]; exact hv_lt)
      obtain ⟨hv', _, hiff, _⟩ := hsp
      have hb_eq : (⟨F.own.getD (L.getD i 0) 0, node_own_lt hF hv'⟩ : Fin n) = b :=
        Fin.ext (show F.own.getD (L.getD i 0) 0 = b.val by rw [hi_eq]; exact hv_own)
      have ht : ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = true :=
        hiff.mpr ⟨by rw [hi_eq]; exact hv_reg, by rw [hb_eq]; exact hb_al⟩
      have hi_lt_k : i < k := by rw [hk_eq]; exact hi_sz
      have hf := hdead i hi_ge hi_lt_k
      rw [ht] at hf; cases hf
    | inr q =>
      have hq_al : Sum.inr q ∉ s.R := haug.1
      obtain ⟨hup, hYq⟩ := (dummy_aug_iff hX hH hinv.reach q u hq_al hu_al).mp haug
      subst u
      obtain ⟨i, hi_sz, hi_ge, hi_eq⟩ := hinv.inL_complete_dummy q.1 q.2 hq_al hYq
      have hmem : L.getD i 0 ∈ L.toList := getD_mem_toList L i 0 hi_sz
      have hsp := (hmAlive_spec hF hX hH hinv p (L.getD i 0) 0 hmem).2.2 (by rw [hi_eq]; omega)
      obtain ⟨q', hq', hq_eq, _, hiff, _⟩ := hsp
      have hqq : q' = q.1 := Fin.ext (by rw [hi_eq] at hq_eq; omega)
      have hsub_eq : (⟨q', hq'⟩ : {x : Fin n // x ∈ Qset H' X p}) = q := Subtype.ext hqq
      have ht : ((hmAlive n F.M F S (L.getD i 0)).run 0).1 = true := hiff.mpr (hsub_eq ▸ ⟨hq_al, hYq⟩)
      have hi_lt_k : i < k := by rw [hk_eq]; exact hi_sz
      have hf := hdead i hi_ge hi_lt_k
      rw [ht] at hf; cases hf
  dsimp only; rw [hW_eq]; dsimp only
  exact ⟨hk0k, hkle, hck, hinv1, hrem, rfl, rfl, rfl, rfl, halive_k, hno_aug⟩

private lemma hmIter_step2a_spec {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (hFeq : F = ((preprocess I).run 0).1)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} {S : HMSt} (hinv : HMInv H H' I p X F s S)
    {fuel : ℕ} (hfuel : F.M < fuel)
    (u : Fin n) (active : Array ℕ)
    (hact_tl : S.active.toList = active.toList ++ [u.val])
    (hact_sz : active.size + 1 = S.active.size)
    (hu_al : Sum.inl u ∉ s.R) (hu_in : S.Yin.getD u.val none = none)
    (e : ℕ) (he_lt : e < F.M) (he_gid : F.gid.getD e 0 = u.val)
    (he_reg : S.inReg.getD e false = true)
    (ha_al : Sum.inl ⟨F.own.getD e 0, node_own_lt hF he_lt⟩ ∉ s.R) (c0 : ℕ) :
    let S1 : HMSt := { S with active := active }
    let prog : Prog (Option HMSt) := do
      let s_ag ← rd F.own e 0
      let u' ← rd S1.Y s_ag none
      let Y ← wr S1.Y s_ag (some u.val)
      let Yin ← wr S1.Yin u.val (some s_ag)
      let Yin ← match u' with
        | some w => wr Yin w none
        | none => opn 1 Yin
      let S2 ← hmAdvance F fuel { S1 with Y := Y, Yin := Yin } s_ag e
      let active2 ← match u' with
        | some w => push S2.active w
        | none => opn 1 S2.active
      pure (some { S2 with active := active2 })
    let res := prog.run c0
    ∃ (S' : HMSt) (s' : HMState (Qset H' X p)),
      res.1 = some S' ∧
      HMStep H' p (Qset H' X p) s s' ∧
      HMInv H H' I p X F s' S' ∧
      mHM n F S' + 3 ≤ mHM n F S ∧
      remInL n S' = remInL n S ∧
      res.2 + 5 * unRooted n S' + 5 * unScannedRoot n F S' + 4 * aliveReg F S' ≤
        c0 + 12 + 5 * unRooted n S + 5 * unScannedRoot n F S + 4 * aliveReg F S := by
  let a : Fin n := ⟨F.own.getD e 0, node_own_lt hF he_lt⟩
  let S1 : HMSt := { S with active := active }
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, _, _⟩ := step_invariants H H' p X hX hH _ hQ s hinv.reach
  obtain ⟨y_old, hYa, hroot_a⟩ := hinv.root_spec a ha_al
  have hS1_Ya : S1.Y.getD a.val none = some (enc y_old) := by
    simpa [S1, enc] using hinv.Y_spec (.inl a) |>.trans (by rw [hYa]; rfl)
  have hu_noin : ∀ z, s.Y z ≠ some (.inl u) := (hinv.Yin_spec (.inl u)).2.mp hu_in
  have huU : Sum.inl u ∈ s.U := ⟨hu_al, hu_noin⟩
  obtain ⟨yu, hYu⟩ := real_Y_some hX hH hinv.reach u hu_al
  have hu_notV : Sum.inl u ∉ s.V := fun hV => by have h := hV.2; rw [hYu] at h; cases h
  have hUV : s.U ≠ s.V := fun heq => hu_notV (heq ▸ huU)
  have ha_notV : Sum.inl a ∉ s.V := fun hV => by have h := hV.2; rw [hYa] at h; cases h
  have hlt_au : H'.lt a (tildeIota p y_old) u :=
    (hinv.reg_iff a ha_al y_old hYa e he_lt rfl u he_gid).mp he_reg
  have haug_au : s.Aug H' p (.inl a) (.inl u) :=
    (real_aug_iff hX hH hinv.reach a u ha_al hu_al y_old hYa).mpr hlt_au
  set s' : HMState (Qset H' X p) := { s with Y := Function.update s.Y (.inl a) (some (.inl u)) }
  have hstep : HMStep H' p (Qset H' X p) s s' := by
    convert HMStep.step2a s (.inl a) (.inl u) y_old hUV huU haug_au ha_notV hYa
  have hy_ne_u : y_old ≠ .inl u := fun h => hu_noin (.inl a) (h ▸ hYa)
  have hency_ne_u : enc y_old ≠ u.val := fun h => hy_ne_u (enc_inj h)
  let Y1 := S1.Y.setIfInBounds a.val (some u.val)
  let Yin1 := S1.Yin.setIfInBounds u.val (some a.val)
  let Yin2 := Yin1.setIfInBounds (enc y_old) none
  let S_pre : HMSt := { S1 with Y := Y1, Yin := Yin2 }
  have hadv_thm := hmAdvance_spec n H H' I p X fuel s S_pre a y_old e (c0 + 5) hI hX hH hinv.reach
  dsimp only at hadv_thm
  rw [← hFeq] at hadv_thm
  have hadv := hadv_thm hfuel hinv.cnt_size hinv.inReg_size hinv.rootN_size
    ha_al hYa hroot_a (hinv.reg_iff a ha_al y_old hYa) (hinv.cnt_spec a ha_al)
    he_lt rfl he_reg
  obtain ⟨S2, c_adv, hadv_eq⟩ : ∃ x y, (hmAdvance F fuel S_pre a.val e).run (c0 + 5) = (x, y) := ⟨_, _, rfl⟩
  rw [hadv_eq] at hadv; dsimp only at hadv
  obtain ⟨hS2_inQ, hS2_Y, hS2_Yin, hS2_R, hS2_vroot, hS2_inL, hS2_inP, hS2_act, hS2_blk,
    hS2_cnt_s, hS2_ir_s, hS2_rn_s, hS2_rn_oth, hS2_rn_a, hS2_oth, hS2_reg_a, hS2_cnt_a,
    hS2_ir_sub, hS2_ir_e, hS2_alive_lt, hS2_pot⟩ := hadv
  let S' : HMSt := { S2 with active := S2.active.push (enc y_old) }
  have hrun : (do
      let s_ag ← rd F.own e 0
      let u' ← rd S1.Y s_ag none
      let Y ← wr S1.Y s_ag (some u.val)
      let Yin ← wr S1.Yin u.val (some s_ag)
      let Yin ← match u' with
        | some w => wr Yin w none
        | none => opn 1 Yin
      let S2 ← hmAdvance F fuel { S1 with Y := Y, Yin := Yin } s_ag e
      let active2 ← match u' with
        | some w => push S2.active w
        | none => opn 1 S2.active
      pure (some { S2 with active := active2 })).run c0 = (some S', c_adv + 1) := by
    rw [run_bind, run_rd]; dsimp only
    rw [run_bind, run_rd]; dsimp only
    change (do
      let Y ← wr S1.Y a.val (some u.val)
      let Yin ← wr S1.Yin u.val (some a.val)
      let Yin ← match S1.Y.getD a.val none with
        | some w => wr Yin w none
        | none => opn 1 Yin
      let S2 ← hmAdvance F fuel { S1 with Y := Y, Yin := Yin } a.val e
      let active2 ← match S1.Y.getD a.val none with
        | some w => push S2.active w
        | none => opn 1 S2.active
      pure (some { S2 with active := active2 })).run (c0 + 2) = _
    rw [hS1_Ya]
    simp only [run_bind, run_wr, run_push, run_pure]
    have h5 : c0 + 2 + 1 + 1 + 1 = c0 + 5 := by omega
    rw [h5]
    change (match (hmAdvance F fuel S_pre a.val e).run (c0 + 5) with
      | (S2, c) => (some { S2 with active := S2.active.push (enc y_old) }, c + 1)) = _
    rw [hadv_eq]
  have hY_sz : S'.Y.size = 2 * n := by
    change S2.Y.size = _; rw [hS2_Y]; simp [S_pre, Y1, S1, hinv.Y_size]
  have hYin_sz : S'.Yin.size = 2 * n := by
    change S2.Yin.size = _; rw [hS2_Yin]; simp [S_pre, Yin2, Yin1, S1, hinv.Yin_size]
  have hY_get : ∀ i, S'.Y.getD i none = if i = a.val then some u.val else S.Y.getD i none := by
    intro i; change S2.Y.getD i none = _; rw [hS2_Y]
    change (S1.Y.setIfInBounds a.val (some u.val)).getD i none = _
    rw [getD_setIfInBounds]; simp [S1, hinv.Y_size, show a.val < 2 * n by omega]
  have hYin_get : ∀ i, S'.Yin.getD i none =
      if i = enc y_old then none else if i = u.val then some a.val else S.Yin.getD i none := by
    intro i; change S2.Yin.getD i none = _; rw [hS2_Yin]
    change (Yin1.setIfInBounds (enc y_old) none).getD i none = _
    rw [getD_setIfInBounds]
    have hY1s : Yin1.size = 2 * n := by simp [Yin1, S1, hinv.Yin_size]
    have hylt : enc y_old < 2 * n := enc_lt y_old
    by_cases hy : i = enc y_old
    · simp [hy, hY1s, hylt]
    · simp only [hy, false_and, ↓reduceIte]
      change (S1.Yin.setIfInBounds u.val (some a.val)).getD i none = _
      rw [getD_setIfInBounds]; simp [S1, hinv.Yin_size, show u.val < 2 * n by omega]
  have hR_eq : S'.R = S.R := hS2_R
  have hinQ_eq : S'.inQ = S.inQ := hS2_inQ
  have hvroot_eq : S'.vroot = S.vroot := hS2_vroot
  have hinL_eq : S'.inL = S.inL := hS2_inL
  have hinP_eq : S'.inP = S.inP := hS2_inP
  have hblk_eq : S'.blocked = S.blocked := hS2_blk
  have hact_eq : S'.active = active.push (enc y_old) := by change S2.active.push _ = _; rw [hS2_act]
  have hinv' : HMInv H H' I p X F s' S' :=
    { reach := Relation.ReflTransGen.tail hinv.reach hstep,
      inQ_size := hinQ_eq ▸ hinv.inQ_size,
      Y_size := hY_sz, Yin_size := hYin_sz, R_size := hR_eq ▸ hinv.R_size,
      inReg_size := hS2_ir_s, cnt_size := hS2_cnt_s, rootN_size := hS2_rn_s,
      vroot_size := hvroot_eq ▸ hinv.vroot_size, inL_size := hinL_eq ▸ hinv.inL_size,
      inP_size := hinP_eq ▸ hinv.inP_size,
      inQ_iff := hinQ_eq ▸ hinv.inQ_iff,
      R_real := hR_eq ▸ hinv.R_real, R_dummy := hR_eq ▸ hinv.R_dummy,
      Y_spec := fun x => by
        rw [hY_get]
        by_cases hxa : x = .inl a
        · subst hxa; simp [s', enc]
        · have hne : enc x ≠ a.val := fun h => hxa (enc_inj h)
          simp only [hne, ↓reduceIte, s', Function.update_of_ne hxa]
          exact hinv.Y_spec x,
      Y_unused := fun b hb => by
        rw [hY_get, if_neg (by omega)]; exact hinv.Y_unused b hb,
      Yin_spec := fun y => by
        rw [hYin_get]
        by_cases hy_old : y = y_old
        · subst y
          simp only [↓reduceIte, reduceCtorEq, false_iff, true_iff]
          constructor
          · intro x hx
            by_cases hxa : x = .inl a
            · subst hxa; simp only [s', Function.update_self, Option.some.injEq] at hx
              exact hy_ne_u hx.symm
            · simp only [s', Function.update_of_ne hxa] at hx
              exact hxa (hsub.2 x (.inl a) y_old hx hYa)
          · intro x hx
            by_cases hxa : x = .inl a
            · subst hxa; simp only [s', Function.update_self, Option.some.injEq] at hx
              exact hy_ne_u hx.symm
            · simp only [s', Function.update_of_ne hxa] at hx
              exact hxa (hsub.2 x (.inl a) y_old hx hYa)
        · have hne1 : enc y ≠ enc y_old := fun h => hy_old (enc_inj h)
          simp only [hne1, ↓reduceIte]
          by_cases hyu : y = .inl u
          · subst hyu
            simp only [enc, Sum.elim_inl, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff,
              not_forall, not_ne_iff]
            refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ⟨.inl a, by simp [s']⟩⟩
            · have hxa : x = .inl a := enc_inj hx.symm; subst hxa; simp [s']
            · by_cases hxa : x = .inl a
              · subst hxa; rfl
              · simp only [s', Function.update_of_ne hxa] at hx
                exact absurd hx (hu_noin x)
          · have hne2 : enc y ≠ u.val := fun h => hyu (enc_inj h)
            simp only [hne2, ↓reduceIte]
            have hiff : ∀ x, s'.Y x = some y ↔ s.Y x = some y := fun x => by
              by_cases hxa : x = .inl a
              · subst hxa; simp only [s', Function.update_self, hYa, Option.some.injEq]
                exact ⟨fun h => absurd h.symm hyu, fun h => absurd h.symm hy_old⟩
              · simp only [s', Function.update_of_ne hxa]
            refine ⟨fun x => (hinv.Yin_spec y).1 x |>.trans (hiff x).symm,
              (hinv.Yin_spec y).2.trans (forall_congr' fun x => not_congr (hiff x).symm)⟩,
      root_spec := fun b hb_al => by
        by_cases hba : b = a
        · subst b
          refine ⟨.inl u, by simp [s'], Or.inr ⟨e, he_lt, hS2_rn_a, rfl, he_gid, hS2_ir_e, ?_⟩⟩
          intro hap hup
          dsimp only [tildeIota] at hup
          have hlt_ap : H'.lt a (tildeIota p y_old) p := by rw [hup] at hlt_au; exact hlt_au
          exact not_lt_p_of_Y hX hH hinv.reach a hap ha_al y_old hYa hlt_ap
        · obtain ⟨yb, hYb, hrb⟩ := hinv.root_spec b hb_al
          have hne_ba : b.val ≠ a.val := Fin.val_ne_of_ne hba
          refine ⟨yb, by simp [s', hba, hYb], ?_⟩
          rcases hrb with ⟨h1, h2, h3, h4⟩ | ⟨r, hr_lt, h1, h2, h3, h4, h5⟩
          · left
            refine ⟨(hS2_rn_oth b.val b.isLt hne_ba).trans h1, h2, hvroot_eq ▸ h3, fun v hv => ?_⟩
            obtain ⟨hv_lt, hv_own, hv_ir⟩ := h4 v (hvroot_eq ▸ hv)
            exact ⟨hv_lt, hv_own, (hS2_oth v hv_lt (by omega)).1.trans hv_ir⟩
          · right
            refine ⟨r, hr_lt, (hS2_rn_oth b.val b.isLt hne_ba).trans h1, h2, h3,
              (hS2_oth r hr_lt (by omega)).1.trans h4, h5⟩,
      reg_iff := fun b hb_al y hYb v hv hvo c hgc => by
        by_cases hba : b = a
        · subst hba
          simp only [s', Function.update_self, Option.some.injEq] at hYb
          subst hYb
          exact hS2_reg_a v hv hvo u c he_gid hgc
        · have hne_ba : Sum.inl b ≠ (Sum.inl a : Tilde (Qset H' X p)) := fun h => hba (Sum.inl.inj h)
          simp only [s', Function.update_of_ne hne_ba] at hYb
          have hne : F.own.getD v 0 ≠ a.val := by rw [hvo]; exact Fin.val_ne_of_ne hba
          rw [(hS2_oth v hv hne).1]
          exact hinv.reg_iff b hb_al y hYb v hv hvo c hgc,
      cnt_spec := fun b hb_al v hv hvo hirv => by
        by_cases hba : b = a
        · subst hba
          dsimp only
          rw [hS2_rn_a]
          exact hS2_cnt_a v hv hvo hirv
        · have hne_ba : b.val ≠ a.val := Fin.val_ne_of_ne hba
          have hne_v : F.own.getD v 0 ≠ a.val := by rw [hvo]; exact hne_ba
          have hov := hS2_oth v hv hne_v
          rw [hov.1] at hirv
          dsimp only
          rw [hov.2, hS2_rn_oth b.val b.isLt hne_ba, hvroot_eq]
          have hfilt : (F.dnF.getD v #[]).toList.filter (fun w => S2.inReg.getD w false) =
              (F.dnF.getD v #[]).toList.filter (fun w => S.inReg.getD w false) := by
            apply List.filter_congr
            intro w hw_dn
            have hw_lt : w < F.M := hF.dnF_lt v hv w hw_dn
            have hw_own : F.own.getD w 0 = b.val := by
              obtain ⟨bw, i, hi, hw_eq, hown_w, _⟩ := node_decomp hF hw_lt
              have hup := ((hF.dnF_iff w hw_lt v).mp hw_dn).2
              rw [hw_eq] at hup
              obtain ⟨j, hj, hv_eq, _⟩ := (hF.upF_spec bw i hi v).mp hup
              have hown_v := (hF.node_spec bw j hj).2.1
              rw [← hv_eq] at hown_v; omega
            exact (hS2_oth w hw_lt (by omega)).1
          rw [hfilt]
          exact hinv.cnt_spec b hb_al v hv hvo hirv,
      inL_entry_valid := hinL_eq ▸ hinv.inL_entry_valid,
      inL_nodup := hinL_eq ▸ hinv.inL_nodup,
      inP_le := fun w => by rw [hinP_eq, hinL_eq]; exact hinv.inP_le w,
      inL_complete_real := fun w v hv hgv hirv hown => by
        rw [hinL_eq, hinP_eq]
        exact hinv.inL_complete_real w v hv hgv (hS2_ir_sub v hv hirv) hown,
      inL_complete_dummy := fun q hq hq_al hYq => by
        rw [hinL_eq, hinP_eq]
        have hYq0 : s.Y (.inr ⟨q, hq⟩) = none := by
          simpa [s'] using hYq
        exact hinv.inL_complete_dummy q hq hq_al hYq0,
      active_lt := fun x hx => by
        rw [hact_eq, Array.toList_push, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hinv.active_lt x (by rw [hact_tl]; exact List.mem_append_left _ hx)
        · exact enc_lt y_old,
      blocked_lt := hblk_eq ▸ hinv.blocked_lt,
      sources_covered := fun x hxU hxV => by
        by_cases hxy : x = y_old
        · left; subst hxy; rw [hact_eq, Array.toList_push]; simp
        · have hxU0 : x ∈ s.U := by
            refine ⟨hxU.1, fun z hYz => ?_⟩
            by_cases hza : z = .inl a
            · subst hza; rw [hYa] at hYz; exact hxy (Option.some.inj hYz).symm
            · exact hxU.2 z (by simp [s', hza, hYz])
          have hxV0 : x ∉ s.V := fun hV => hxV ⟨hV.1, by
            by_cases hxa : x = .inl a
            · subst hxa; exact absurd hV ha_notV
            · simp [s', hxa, hV.2]⟩
          have hxu : x ≠ .inl u := fun h => by
            subst h; exact hxU.2 (.inl a) (by simp [s'])
          rcases hinv.sources_covered x hxU0 hxV0 with ha | hb
          · left; rw [hact_tl, List.mem_append, List.mem_singleton] at ha
            rw [hact_eq, Array.toList_push, List.mem_append]
            exact Or.inl (ha.resolve_right (fun h => hxu (enc_inj h)))
          · right; rw [hblk_eq]; exact hb,
      blocked_no_aug := fun x hx z haug' =>
        hinv.blocked_no_aug x (hblk_eq ▸ hx) z (hmStep_aug_mono hX hH hinv.reach hstep z x haug') }
  have hdum_eq : unusedDummy n S' = unusedDummy n S := by
    unfold unusedDummy
    congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hR_eq, hY_get,
      show n + q.val ≠ a.val by omega, ↓reduceIte]
  have hnotir_eq : notIrrel n S' = notIrrel n S := by unfold notIrrel; rw [hR_eq]
  have hact_eq_sz : S'.active.size = S.active.size := by rw [hact_eq, Array.size_push]; omega
  have hblk_eq_sz : S'.blocked.size = S.blocked.size := by rw [hblk_eq]
  have hrem_eq : remInL n S' = remInL n S := by unfold remInL; rw [hinL_eq, hinP_eq]
  have hm_drop : mHM n F S' + 3 ≤ mHM n F S := by
    unfold mHM aliveReg
    rw [hdum_eq, hnotir_eq, hact_eq_sz, hblk_eq_sz]
    dsimp only [S_pre, S1] at hS2_alive_lt
    have hir_eq : (Finset.univ.filter (fun v : Fin F.M => S'.inReg.getD v.val false = true)).card =
        (Finset.univ.filter (fun v : Fin F.M => S2.inReg.getD v.val false = true)).card := rfl
    rw [hir_eq]
    omega
  dsimp only; rw [hrun]; dsimp only
  refine ⟨S', s', rfl, hstep, hinv', hm_drop, hrem_eq, ?_⟩
  unfold unRooted unScannedRoot aliveReg
  dsimp only [S_pre, S1] at hS2_pot
  dsimp only [S']
  omega

private lemma hmIter_step2b_spec {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} {S : HMSt} (hinv : HMInv H H' I p X F s S)
    (active : Array ℕ)
    (hact_tl : S.active.toList = active.toList ++ [p.val])
    (hact_sz : active.size + 1 = S.active.size)
    (hp_al : Sum.inl p ∉ s.R) (hp_in : S.Yin.getD p.val none = none)
    (q : Fin n) (hqQ : q ∈ Qset H' X p)
    (hq_al : Sum.inr ⟨q, hqQ⟩ ∉ s.R) (hYq : s.Y (.inr ⟨q, hqQ⟩) = none) (c0 : ℕ) :
    let S1 : HMSt := { S with active := active }
    let e := F.M + q.val
    let prog : Prog (Option HMSt) := do
      let qt ← opn 2 (n + (e - F.M))
      let Y ← wr S1.Y qt (some p.val)
      let Yin ← wr S1.Yin p.val (some qt)
      let qin ← rd Yin qt none
      let rq ← rd S1.R qt true
      let blocked ← if qin.isNone && !rq then push S1.blocked qt else opn 1 S1.blocked
      pure (some { S1 with Y := Y, Yin := Yin, blocked := blocked })
    let res := prog.run c0
    ∃ (S' : HMSt) (s' : HMState (Qset H' X p)),
      res.1 = some S' ∧
      HMStep H' p (Qset H' X p) s s' ∧
      HMInv H H' I p X F s' S' ∧
      mHM n F S' + 4 ≤ mHM n F S ∧
      remInL n S' = remInL n S ∧ unRooted n S' = unRooted n S ∧
      unScannedRoot n F S' = unScannedRoot n F S ∧ aliveReg F S' = aliveReg F S ∧
      res.2 ≤ c0 + 7 := by
  let S1 : HMSt := { S with active := active }
  let qt := n + q.val
  have hsub_e : F.M + q.val - F.M = q.val := by omega
  have hp_noin : ∀ z, s.Y z ≠ some (.inl p) := (hinv.Yin_spec (.inl p)).2.mp hp_in
  have hpU : Sum.inl p ∈ s.U := ⟨hp_al, hp_noin⟩
  obtain ⟨yp, hYp⟩ := real_Y_some hX hH hinv.reach p hp_al
  have hp_notV : Sum.inl p ∉ s.V := fun hV => by have h := hV.2; rw [hYp] at h; cases h
  have hUV : s.U ≠ s.V := fun heq => hp_notV (heq ▸ hpU)
  have haug : s.Aug H' p (.inr ⟨q, hqQ⟩) (.inl p) :=
    (dummy_aug_iff hX hH hinv.reach ⟨q, hqQ⟩ p hq_al hp_al).mpr ⟨rfl, hYq⟩
  have hqV : Sum.inr ⟨q, hqQ⟩ ∈ s.V := ⟨hq_al, hYq⟩
  set s' : HMState (Qset H' X p) := { s with Y := Function.update s.Y (.inr ⟨q, hqQ⟩) (some (.inl p)) }
  have hstep : HMStep H' p (Qset H' X p) s s' := by
    convert HMStep.step2b s (.inr ⟨q, hqQ⟩) (.inl p) hUV hpU haug hqV
  let Y1 := S1.Y.setIfInBounds qt (some p.val)
  let Yin1 := S1.Yin.setIfInBounds p.val (some qt)
  let cond := (Yin1.getD qt none).isNone && !S1.R.getD qt true
  let blk1 := if cond then S1.blocked.push qt else S1.blocked
  let S' : HMSt := { S1 with Y := Y1, Yin := Yin1, blocked := blk1 }
  have hrun : (do
      let qt' ← opn 2 (n + (F.M + q.val - F.M))
      let Y ← wr S1.Y qt' (some p.val)
      let Yin ← wr S1.Yin p.val (some qt')
      let qin ← rd Yin qt' none
      let rq ← rd S1.R qt' true
      let blocked ← if qin.isNone && !rq then push S1.blocked qt' else opn 1 S1.blocked
      pure (some { S1 with Y := Y, Yin := Yin, blocked := blocked })).run c0 = (some S', c0 + 7) := by
    rw [run_bind, run_opn]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [run_bind, run_rd]; dsimp only
    rw [run_bind, run_rd]; dsimp only
    have h6 : c0 + 2 + 1 + 1 + 1 + 1 = c0 + 6 := by omega
    rw [h6]
    by_cases hc : cond = true
    · have hif : (((S1.Yin.setIfInBounds p.val (some (n + (F.M + q.val - F.M)))).getD
          (n + (F.M + q.val - F.M)) none).isNone && !S1.R.getD (n + (F.M + q.val - F.M)) true) = true := by
        simpa [hsub_e, qt, Yin1, cond] using hc
      rw [if_pos hif, run_bind, run_push, run_pure]
      exact Prod.ext (by simp [S', blk1, Y1, Yin1, qt, hsub_e, hc]) (by omega)
    · have hif : ¬ ((((S1.Yin.setIfInBounds p.val (some (n + (F.M + q.val - F.M)))).getD
          (n + (F.M + q.val - F.M)) none).isNone && !S1.R.getD (n + (F.M + q.val - F.M)) true) = true) := by
        simpa [hsub_e, qt, Yin1, cond] using hc
      rw [if_neg hif, run_bind, run_opn, run_pure]
      exact Prod.ext (by simp [S', blk1, Y1, Yin1, qt, hsub_e, hc]) (by omega)
  have hqt_lt : qt < 2 * n := by have := q.isLt; omega
  have hqt_ne_p : qt ≠ p.val := by have := p.isLt; omega
  have hY_get : ∀ i, S'.Y.getD i none = if i = qt then some p.val else S.Y.getD i none := by
    intro i; change (S1.Y.setIfInBounds qt (some p.val)).getD i none = _
    rw [getD_setIfInBounds]; simp [S1, hinv.Y_size, hqt_lt]
  have hYin_get : ∀ i, S'.Yin.getD i none = if i = p.val then some qt else S.Yin.getD i none := by
    intro i; change (S1.Yin.setIfInBounds p.val (some qt)).getD i none = _
    rw [getD_setIfInBounds]; simp [S1, hinv.Yin_size, show p.val < 2 * n by omega]
  have hR_qt : S.R.getD qt true = false := Bool.eq_false_iff.mpr fun ht => hq_al ((hinv.R_dummy q).mp ht hqQ)
  have hY_qt : S.Y.getD qt none = none := by
    have := hinv.Y_spec (.inr ⟨q, hqQ⟩); simpa [enc, qt, hYq] using this
  have hinv' : HMInv H H' I p X F s' S' :=
    { reach := Relation.ReflTransGen.tail hinv.reach hstep,
      inQ_size := hinv.inQ_size,
      Y_size := by simp [S', Y1, S1, hinv.Y_size],
      Yin_size := by simp [S', Yin1, S1, hinv.Yin_size],
      R_size := hinv.R_size, inReg_size := hinv.inReg_size, cnt_size := hinv.cnt_size,
      rootN_size := hinv.rootN_size, vroot_size := hinv.vroot_size,
      inL_size := hinv.inL_size, inP_size := hinv.inP_size,
      inQ_iff := hinv.inQ_iff, R_real := hinv.R_real, R_dummy := hinv.R_dummy,
      Y_spec := fun x => by
        rw [hY_get]
        by_cases hxq : x = .inr ⟨q, hqQ⟩
        · subst hxq; simp [s', enc, qt]
        · have hne : enc x ≠ qt := fun h => hxq (enc_inj h)
          simp only [hne, ↓reduceIte, s', Function.update_of_ne hxq]
          exact hinv.Y_spec x,
      Y_unused := fun b hb => by
        rw [hY_get, if_neg (fun h => hb (by have : b = q := Fin.ext (by omega); exact this ▸ hqQ))]
        exact hinv.Y_unused b hb,
      Yin_spec := fun y => by
        rw [hYin_get]
        by_cases hyp : y = .inl p
        · subst hyp
          simp only [enc, Sum.elim_inl, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_iff,
            not_forall, not_ne_iff]
          refine ⟨fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ⟨.inr ⟨q, hqQ⟩, by simp [s']⟩⟩
          · have hxq : x = .inr ⟨q, hqQ⟩ := enc_inj hx.symm; subst hxq; simp [s']
          · by_cases hxq : x = .inr ⟨q, hqQ⟩
            · subst hxq; rfl
            · simp only [s', Function.update_of_ne hxq] at hx
              exact absurd hx (hp_noin x)
        · have hne : enc y ≠ p.val := fun h => hyp (enc_inj h)
          simp only [hne, ↓reduceIte]
          have hiff : ∀ x, s'.Y x = some y ↔ s.Y x = some y := fun x => by
            by_cases hxq : x = .inr ⟨q, hqQ⟩
            · subst hxq; simp only [s', Function.update_self, hYq, Option.some.injEq, reduceCtorEq]
              exact ⟨fun h => absurd h.symm hyp, fun h => by cases h⟩
            · simp only [s', Function.update_of_ne hxq]
          refine ⟨fun x => (hinv.Yin_spec y).1 x |>.trans (hiff x).symm,
            (hinv.Yin_spec y).2.trans (forall_congr' fun x => not_congr (hiff x).symm)⟩,
      root_spec := fun a ha_al => by
        obtain ⟨y, hYa, hrest⟩ := hinv.root_spec a ha_al
        exact ⟨y, by simp [s', hYa], hrest⟩,
      reg_iff := fun a ha_al y hYa => by
        simp only [s', Function.update_of_ne (by simp : (Sum.inl a : Tilde (Qset H' X p)) ≠ .inr ⟨q, hqQ⟩)] at hYa
        exact hinv.reg_iff a ha_al y hYa,
      cnt_spec := hinv.cnt_spec,
      inL_entry_valid := hinv.inL_entry_valid, inL_nodup := hinv.inL_nodup, inP_le := hinv.inP_le,
      inL_complete_real := hinv.inL_complete_real,
      inL_complete_dummy := fun q' hq' hq'_al hYq' => by
        have hne : q' ≠ q := fun h => by
          subst h; simp [s'] at hYq'
        have hYq0 : s.Y (.inr ⟨q', hq'⟩) = none := by
          simpa [s', show (⟨q', hq'⟩ : {x // x ∈ Qset H' X p}) ≠ ⟨q, hqQ⟩ from fun h => hne (congrArg Subtype.val h)] using hYq'
        exact hinv.inL_complete_dummy q' hq' hq'_al hYq0,
      active_lt := fun x hx => hinv.active_lt x (by rw [hact_tl]; exact List.mem_append_left _ hx),
      blocked_lt := fun x hx => by
        change x ∈ blk1.toList at hx
        dsimp only [blk1] at hx; split_ifs at hx
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hinv.blocked_lt x hx
          · exact hqt_lt
        · exact hinv.blocked_lt x hx,
      sources_covered := fun x hxU hxV => by
        by_cases hxq : x = .inr ⟨q, hqQ⟩
        · subst hxq; right
          have hcond : cond = true := by
            dsimp only [cond]
            have h1 : Yin1.getD qt none = none := by
              have := hYin_get qt; rw [if_neg hqt_ne_p] at this
              exact this.trans ((hinv.Yin_spec (.inr ⟨q, hqQ⟩)).2.mpr fun z hz =>
                hxU.2 z (by
                  by_cases hzq : z = .inr ⟨q, hqQ⟩
                  · subst hzq; rw [hYq] at hz; cases hz
                  · simp [s', hzq, hz]))
            simp [h1, S1, hR_qt]
          change qt ∈ blk1.toList; simp [blk1, hcond, Array.toList_push]
        · have hxU0 : x ∈ s.U := by
            refine ⟨hxU.1, fun z hYz => ?_⟩
            by_cases hzq : z = .inr ⟨q, hqQ⟩
            · subst hzq; rw [hYq] at hYz; cases hYz
            · exact hxU.2 z (by simp [s', hzq, hYz])
          have hxV0 : x ∉ s.V := fun hV => hxV ⟨hV.1, by simp [s', hxq, hV.2]⟩
          have hxp : x ≠ .inl p := fun h => by
            subst h; exact hxU.2 (.inr ⟨q, hqQ⟩) (by simp [s'])
          rcases hinv.sources_covered x hxU0 hxV0 with ha | hb
          · left; rw [hact_tl, List.mem_append, List.mem_singleton] at ha
            exact ha.resolve_right (fun h => hxp (enc_inj h))
          · right; change enc x ∈ blk1.toList
            dsimp only [blk1]; split_ifs
            · rw [Array.toList_push]; exact List.mem_append_left _ hb
            · exact hb,
      blocked_no_aug := fun x hx z haug' => by
        change enc x ∈ blk1.toList at hx
        dsimp only [blk1] at hx; split_ifs at hx
        · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | heq
          · exact hinv.blocked_no_aug x hx z (hmStep_aug_mono hX hH hinv.reach hstep z x haug')
          · have hxq : x = .inr ⟨q, hqQ⟩ := enc_inj heq
            subst hxq
            exact no_aug_to_dummy hX hH (Relation.ReflTransGen.tail hinv.reach hstep) z ⟨q, hqQ⟩ haug'
        · exact hinv.blocked_no_aug x hx z (hmStep_aug_mono hX hH hinv.reach hstep z x haug') }
  have hdum_drop : unusedDummy n S' + 1 = unusedDummy n S := by
    unfold unusedDummy
    have hsub : Finset.univ.filter (fun q' : Fin n => S.R.getD (n + q'.val) true = false ∧ S.Y.getD (n + q'.val) none = none) =
        insert q (Finset.univ.filter (fun q' : Fin n => S'.R.getD (n + q'.val) true = false ∧ S'.Y.getD (n + q'.val) none = none)) := by
      ext q'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      change _ ↔ q' = q ∨ S.R.getD (n + q'.val) true = false ∧ S'.Y.getD (n + q'.val) none = none
      rw [hY_get]
      by_cases hq' : q' = q
      · subst hq'; simp [qt, hR_qt, hY_qt]
      · have hne : n + q'.val ≠ qt := by intro h; exact hq' (Fin.ext (by omega))
        simp [hq', hne]
    have hnot : q ∉ Finset.univ.filter (fun q' : Fin n => S'.R.getD (n + q'.val) true = false ∧ S'.Y.getD (n + q'.val) none = none) := by
      simp [hY_get, qt]
    rw [hsub, Finset.card_insert_of_notMem hnot]
  have hblk_le : S'.blocked.size ≤ S.blocked.size + 1 := by
    change blk1.size ≤ _; dsimp only [blk1]; split_ifs <;> simp [S1]
  have hm_drop : mHM n F S' + 4 ≤ mHM n F S := by
    unfold mHM
    have h1 : aliveReg F S' = aliveReg F S := rfl
    have h2 : notIrrel n S' = notIrrel n S := rfl
    have h3 : S'.active.size = active.size := rfl
    omega
  dsimp only; rw [hrun]; dsimp only
  exact ⟨S', s', rfl, hstep, hinv', hm_drop, rfl, rfl, rfl, rfl, le_rfl⟩

private lemma hmIter_step3_spec {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {s : HMState (Qset H' X p)} {S : HMSt} (hinv : HMInv H H' I p X F s S)
    (hact_empty : S.active = #[])
    (u u' : ℕ) (blocked : Array ℕ)
    (hblk_tl : S.blocked.toList = blocked.toList ++ [u])
    (hblk_sz : blocked.size + 1 = S.blocked.size)
    (hru : S.R.getD u true = false) (hyin : S.Yin.getD u none = none)
    (hy : S.Y.getD u none = some u') (c0 : ℕ) :
    let S0 : HMSt := { S with blocked := blocked }
    let prog : Prog (Option HMSt) := do
      let R ← wr S0.R u true
      let Y ← wr S0.Y u none
      let Yin ← wr S0.Yin u' none
      let active ← push S0.active u'
      pure (some { S0 with R := R, Y := Y, Yin := Yin, active := active })
    let res := prog.run c0
    ∃ (S' : HMSt) (s' : HMState (Qset H' X p)),
      res.1 = some S' ∧
      HMStep H' p (Qset H' X p) s s' ∧
      HMInv H H' I p X F s' S' ∧
      mHM n F S' + 3 ≤ mHM n F S ∧
      remInL n S' = remInL n S ∧ unRooted n S' = unRooted n S ∧
      unScannedRoot n F S' = unScannedRoot n F S ∧ aliveReg F S' = aliveReg F S ∧
      res.2 ≤ c0 + 4 := by
  let S0 : HMSt := { S with blocked := blocked }
  have hu_lt : u < 2 * n := hinv.blocked_lt u (by rw [hblk_tl]; simp)
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, hV_sub, _⟩ := step_invariants H H' p X hX hH _ hQ s hinv.reach
  obtain ⟨x, hx_enc, hx_al⟩ : ∃ x : Tilde (Qset H' X p), enc x = u ∧ x ∉ s.R := by
    by_cases hlt : u < n
    · refine ⟨.inl ⟨u, hlt⟩, rfl, fun h => ?_⟩
      have := (hinv.R_real ⟨u, hlt⟩).mpr h; rw [hru] at this; cases this
    · let q : Fin n := ⟨u - n, by omega⟩
      have hqu : n + q.val = u := by dsimp only [q]; omega
      have hnot : ¬ ∀ h : q ∈ Qset H' X p, Sum.inr ⟨q, h⟩ ∈ s.R := fun hall => by
        have := (hinv.R_dummy q).mpr hall; rw [hqu, hru] at this; cases this
      rw [Classical.not_forall] at hnot
      obtain ⟨hq, hq_al⟩ := hnot
      exact ⟨.inr ⟨q, hq⟩, hqu, hq_al⟩
  have hx_noin : ∀ z, s.Y z ≠ some x := (hinv.Yin_spec x).2.mp (hx_enc ▸ hyin)
  have hxU : x ∈ s.U := ⟨hx_al, hx_noin⟩
  have hYx_map : (s.Y x).map enc = some u' := by rw [← hinv.Y_spec x, hx_enc, hy]
  obtain ⟨y_t, hYx, hy_enc⟩ : ∃ y_t, s.Y x = some y_t ∧ enc y_t = u' := by
    cases h : s.Y x with
    | none => rw [h] at hYx_map; cases hYx_map
    | some y => rw [h] at hYx_map; exact ⟨y, rfl, Option.some.inj hYx_map⟩
  have hx_notV : x ∉ s.V := fun hV => by have h := hV.2; rw [hYx] at h; cases h
  have hUV : s.U ≠ s.V := fun heq => hx_notV (heq ▸ hxU)
  have hno_aug : ∀ a v, v ∈ s.U → ¬ s.Aug H' p a v := by
    intro a v hvU
    by_cases hvV : v ∈ s.V
    · obtain ⟨q, rfl⟩ := hV_sub hvV
      exact no_aug_to_dummy hX hH hinv.reach a q
    · rcases hinv.sources_covered v hvU hvV with ha | hb
      · rw [hact_empty] at ha; simp at ha
      · exact hinv.blocked_no_aug v hb a
  set s' : HMState (Qset H' X p) := { Y := Function.update s.Y x none, R := insert x s.R }
  have hstep : HMStep H' p (Qset H' X p) s s' := by
    convert HMStep.step3 s x y_t hUV hno_aug hxU hx_notV hYx
  let R1 := S0.R.setIfInBounds u true
  let Y1 := S0.Y.setIfInBounds u none
  let Yin1 := S0.Yin.setIfInBounds u' none
  let act1 := S0.active.push u'
  let S' : HMSt := { S0 with R := R1, Y := Y1, Yin := Yin1, active := act1 }
  have hrun : (do
      let R ← wr S0.R u true
      let Y ← wr S0.Y u none
      let Yin ← wr S0.Yin u' none
      let active ← push S0.active u'
      pure (some { S0 with R := R, Y := Y, Yin := Yin, active := active })).run c0 = (some S', c0 + 4) := by
    simp only [run_bind, run_wr, run_push, run_pure]; rfl
  have hR_get : ∀ i, S'.R.getD i true = if i = u then true else S.R.getD i true := by
    intro i; change (S0.R.setIfInBounds u true).getD i true = _
    rw [getD_setIfInBounds]; simp [S0, hinv.R_size, hu_lt]
  have hY_get : ∀ i, S'.Y.getD i none = if i = u then none else S.Y.getD i none := by
    intro i; change (S0.Y.setIfInBounds u none).getD i none = _
    rw [getD_setIfInBounds]; simp [S0, hinv.Y_size, hu_lt]
  have hYin_get : ∀ i, S'.Yin.getD i none = if i = u' then none else S.Yin.getD i none := by
    intro i; change (S0.Yin.setIfInBounds u' none).getD i none = _
    rw [getD_setIfInBounds]; simp [S0, hinv.Yin_size, hy_enc ▸ enc_lt y_t]
  have hinv' : HMInv H H' I p X F s' S' :=
    { reach := Relation.ReflTransGen.tail hinv.reach hstep,
      inQ_size := hinv.inQ_size,
      Y_size := by simp [S', Y1, S0, hinv.Y_size],
      Yin_size := by simp [S', Yin1, S0, hinv.Yin_size],
      R_size := by simp [S', R1, S0, hinv.R_size],
      inReg_size := hinv.inReg_size, cnt_size := hinv.cnt_size,
      rootN_size := hinv.rootN_size, vroot_size := hinv.vroot_size,
      inL_size := hinv.inL_size, inP_size := hinv.inP_size,
      inQ_iff := hinv.inQ_iff,
      R_real := fun a => by
        rw [hR_get]
        by_cases hax : Sum.inl a = x
        · subst hax; simp [s', ← hx_enc, enc]
        · have hne : a.val ≠ u := fun h => hax (enc_inj (h.trans hx_enc.symm))
          simp only [s', Set.mem_insert_iff, hne, hax, false_or, ↓reduceIte]
          exact hinv.R_real a,
      R_dummy := fun a => by
        rw [hR_get]
        by_cases hau : n + a.val = u
        · rw [if_pos hau]
          simp only [true_iff]
          intro ha
          have hax : Sum.inr ⟨a, ha⟩ = x := enc_inj (hau.trans hx_enc.symm)
          rw [hax]; exact Set.mem_insert _ _
        · rw [if_neg hau, hinv.R_dummy a]
          refine forall_congr' fun ha => ?_
          have hne : Sum.inr ⟨a, ha⟩ ≠ x := fun h => hau (by rw [← hx_enc, ← h]; rfl)
          simp [s', hne],
      Y_spec := fun z => by
        rw [hY_get]
        by_cases hzx : z = x
        · subst hzx; simp [s', hx_enc]
        · have hne : enc z ≠ u := fun h => hzx (enc_inj (h.trans hx_enc.symm))
          simp only [hne, ↓reduceIte, s', Function.update_of_ne hzx]
          exact hinv.Y_spec z,
      Y_unused := fun a ha => by
        rw [hY_get]; split_ifs
        · rfl
        · exact hinv.Y_unused a ha,
      Yin_spec := fun y => by
        rw [hYin_get]
        by_cases hy_eq : y = y_t
        · subst y
          simp only [hy_enc, ↓reduceIte, reduceCtorEq, false_iff, true_iff]
          constructor
          · intro z hz
            by_cases hzx : z = x
            · subst hzx; simp [s'] at hz
            · simp only [s', Function.update_of_ne hzx] at hz
              exact hzx (hsub.2 z x y_t hz hYx)
          · intro z hz
            by_cases hzx : z = x
            · subst hzx; simp [s'] at hz
            · simp only [s', Function.update_of_ne hzx] at hz
              exact hzx (hsub.2 z x y_t hz hYx)
        · have hne : enc y ≠ u' := fun h => hy_eq (enc_inj (h.trans hy_enc.symm))
          simp only [hne, ↓reduceIte]
          have hiff : ∀ z, s'.Y z = some y ↔ s.Y z = some y := fun z => by
            by_cases hzx : z = x
            · subst hzx; simp only [s', Function.update_self, hYx, Option.some.injEq, reduceCtorEq]
              exact ⟨fun h => False.elim h, fun h => absurd h.symm hy_eq⟩
            · simp only [s', Function.update_of_ne hzx]
          refine ⟨fun z => (hinv.Yin_spec y).1 z |>.trans (hiff z).symm,
            (hinv.Yin_spec y).2.trans (forall_congr' fun z => not_congr (hiff z).symm)⟩,
      root_spec := fun a ha_al => by
        have ha_al0 : Sum.inl a ∉ s.R := fun h => ha_al (Set.mem_insert_of_mem _ h)
        have hne : Sum.inl a ≠ x := fun h => ha_al (h ▸ Set.mem_insert _ _)
        obtain ⟨y, hYa, hrest⟩ := hinv.root_spec a ha_al0
        exact ⟨y, by simp [s', hne, hYa], hrest⟩,
      reg_iff := fun a ha_al y hYa => by
        have ha_al0 : Sum.inl a ∉ s.R := fun h => ha_al (Set.mem_insert_of_mem _ h)
        have hne : Sum.inl a ≠ x := fun h => ha_al (h ▸ Set.mem_insert _ _)
        simp only [s', Function.update_of_ne hne] at hYa
        exact hinv.reg_iff a ha_al0 y hYa,
      cnt_spec := fun a ha_al => hinv.cnt_spec a (fun h => ha_al (Set.mem_insert_of_mem _ h)),
      inL_entry_valid := hinv.inL_entry_valid, inL_nodup := hinv.inL_nodup, inP_le := hinv.inP_le,
      inL_complete_real := fun w v hv hgv hirv ⟨a, ha_own, ha_al⟩ =>
        hinv.inL_complete_real w v hv hgv hirv ⟨a, ha_own, fun h => ha_al (Set.mem_insert_of_mem _ h)⟩,
      inL_complete_dummy := fun q hq hq_al hYq => by
        have hq_al0 : Sum.inr ⟨q, hq⟩ ∉ s.R := fun h => hq_al (Set.mem_insert_of_mem _ h)
        have hne : Sum.inr ⟨q, hq⟩ ≠ x := fun h => hq_al (h ▸ Set.mem_insert _ _)
        simp only [s', Function.update_of_ne hne] at hYq
        exact hinv.inL_complete_dummy q hq hq_al0 hYq,
      active_lt := fun z hz => by
        change z ∈ act1.toList at hz
        simp only [act1, S0, hact_empty, Array.toList_push, List.nil_append,
          List.mem_singleton] at hz
        subst hz; exact hy_enc ▸ enc_lt y_t,
      blocked_lt := fun z hz => hinv.blocked_lt z (by rw [hblk_tl]; exact List.mem_append_left _ hz),
      sources_covered := fun z hzU hzV => by
        by_cases hzy : z = y_t
        · left; subst z; change enc y_t ∈ act1.toList; simp [act1, hy_enc, Array.toList_push]
        · have hzx : z ≠ x := fun h => hzU.1 (h ▸ Set.mem_insert _ _)
          have hzU0 : z ∈ s.U := by
            refine ⟨fun h => hzU.1 (Set.mem_insert_of_mem _ h), fun w hYw => ?_⟩
            by_cases hwx : w = x
            · subst hwx; rw [hYx] at hYw; exact hzy (Option.some.inj hYw).symm
            · exact hzU.2 w (by simp [s', hwx, hYw])
          have hzV0 : z ∉ s.V := fun hV => hzV ⟨hzU.1, by simp [s', hzx, hV.2]⟩
          rcases hinv.sources_covered z hzU0 hzV0 with ha | hb
          · rw [hact_empty] at ha; simp at ha
          · right; rw [hblk_tl, List.mem_append, List.mem_singleton] at hb
            exact hb.resolve_right (fun h => hzx (enc_inj (h.trans hx_enc.symm))),
      blocked_no_aug := fun z hz a haug' =>
        hinv.blocked_no_aug z (by rw [hblk_tl]; exact List.mem_append_left _ hz) a
          (hmStep_aug_mono hX hH hinv.reach hstep a z haug') }
  have hdum_le : unusedDummy n S' ≤ unusedDummy n S := by
    unfold unusedDummy
    apply Finset.card_le_card
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [hR_get, hY_get] at hq
    have hne : n + q.val ≠ u := by intro h; rw [if_pos h] at hq; cases hq.1
    simp only [hne, ↓reduceIte] at hq; exact hq
  have hnotir_drop : notIrrel n S' + 1 = notIrrel n S := by
    unfold notIrrel
    let uf : Fin (2 * n) := ⟨u, hu_lt⟩
    have hsub : Finset.univ.filter (fun z : Fin (2 * n) => S.R.getD z.val true = false) =
        insert uf (Finset.univ.filter (fun z : Fin (2 * n) => S'.R.getD z.val true = false)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hR_get]
      by_cases hzu : z = uf
      · subst hzu; simp [uf, hru]
      · have hne : z.val ≠ u := fun h => hzu (Fin.ext h)
        simp [hzu, hne]
    have hnot : uf ∉ Finset.univ.filter (fun z : Fin (2 * n) => S'.R.getD z.val true = false) := by
      simp [hR_get, uf]
    rw [hsub, Finset.card_insert_of_notMem hnot]
  have hm_drop : mHM n F S' + 3 ≤ mHM n F S := by
    unfold mHM
    have h1 : aliveReg F S' = aliveReg F S := rfl
    have h2 : S'.active.size = S.active.size + 1 := by
      change act1.size = _; simp [act1, S0, hact_empty]
    have h3 : S'.blocked.size = blocked.size := rfl
    omega
  dsimp only; rw [hrun]; dsimp only
  exact ⟨S', s', rfl, hstep, hinv', hm_drop, rfl, rfl, rfl, rfl, le_rfl⟩

private abbrev hmIterStep2a (F : Flat) (fuel : ℕ) (S1 : HMSt) (u e : ℕ) : Prog (Option HMSt) := do
  let s_ag ← rd F.own e 0
  let u' ← rd S1.Y s_ag none
  let Y ← wr S1.Y s_ag (some u)
  let Yin ← wr S1.Yin u (some s_ag)
  let Yin ← match u' with
    | some w => wr Yin w none
    | none => opn 1 Yin
  let S2 ← hmAdvance F fuel { S1 with Y := Y, Yin := Yin } s_ag e
  let active2 ← match u' with
    | some w => push S2.active w
    | none => opn 1 S2.active
  pure (some { S2 with active := active2 })

private abbrev hmIterStep2b (n : ℕ) (F : Flat) (S1 : HMSt) (u e : ℕ) : Prog (Option HMSt) := do
  let qt ← opn 2 (n + (e - F.M))
  let Y ← wr S1.Y qt (some u)
  let Yin ← wr S1.Yin u (some qt)
  let qin ← rd Yin qt none
  let rq ← rd S1.R qt true
  let blocked ← if qin.isNone && !rq then push S1.blocked qt else opn 1 S1.blocked
  pure (some { S1 with Y := Y, Yin := Yin, blocked := blocked })

private abbrev hmIterActive (n : ℕ) (F : Flat) (fuel : ℕ) (S0 : HMSt) (u : ℕ) : Prog (Option HMSt) := do
  let ru ← rd S0.R u true
  let yin ← rd S0.Yin u none
  if ru || yin.isSome then opn 1 (some S0)
  else if n ≤ u then
    let y ← rd S0.Y u none
    if y.isNone then opn 1 (some S0)
    else
      let blocked ← push S0.blocked u
      pure (some { S0 with blocked := blocked })
  else
    let L ← rd S0.inL u #[]
    let k0 ← rd S0.inP u 0
    let k ← whileF fuel k0 (hmScanBody n F S0 L)
    let inP ← wr S0.inP u k
    let S1 := { S0 with inP := inP }
    if k < L.size then
      let e ← rd L k 0
      if e < F.M then hmIterStep2a F fuel S1 u e
      else hmIterStep2b n F S1 u e
    else
      let blocked ← push S1.blocked u
      pure (some { S1 with blocked := blocked })

private abbrev hmIterStep3 (S0 : HMSt) (u u' : ℕ) : Prog (Option HMSt) := do
  let R ← wr S0.R u true
  let Y ← wr S0.Y u none
  let Yin ← wr S0.Yin u' none
  let active ← push S0.active u'
  pure (some { S0 with R := R, Y := Y, Yin := Yin, active := active })

private abbrev hmIterBlocked (S0 : HMSt) (u : ℕ) : Prog (Option HMSt) := do
  let ru ← rd S0.R u true
  let yin ← rd S0.Yin u none
  let y ← rd S0.Y u none
  match y with
  | some u' => if ru || yin.isSome then opn 1 (some S0) else hmIterStep3 S0 u u'
  | none => opn 1 (some S0)

private lemma hmIter_spec {n : ℕ} {H H' : Market (Fin n)} {I : HassePres n} {p : Fin n}
    {X : Equiv.Perm (Fin n)} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (hFeq : F = ((preprocess I).run 0).1)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    {fuel : ℕ} (hfuel : F.M + n < fuel)
    {s : HMState (Qset H' X p)} {S : HMSt} (hinv : HMInv H H' I p X F s S) (c : ℕ) :
    match (hmIter n F fuel S).run (c + 1) with
    | (none, c') => s.IsTerminal ∧ c' ≤ c + 3
    | (some S', c') =>
      ∃ s' : HMState (Qset H' X p),
        HMInv H H' I p X F s' S' ∧
        mHM n F S' < mHM n F S ∧
        c' + phiHM n F S' ≤ c + phiHM n F S := by
  have hQ := Qset_isQChoice H H' X p
  have ⟨hsub, _, _⟩ := step_invariants H H' p X hX hH _ hQ s hinv.reach
  cases htop : S.active.back? with
  | some u =>
    let active := S.active.pop
    have hact_tl : S.active.toList = active.toList ++ [u] := back?_some_toList S.active u htop
    have hact_sz : active.size + 1 = S.active.size := pop_size_of_back?_some S.active u htop
    have hu_lt : u < 2 * n := hinv.active_lt u (by rw [hact_tl]; simp)
    let S0 : HMSt := { S with active := active }
    have hstep0 : (hmIter n F fuel S).run (c + 1) = (hmIterActive n F fuel S0 u).run (c + 2) := by
      rw [hmIter, run_bind, run_pop, htop]; rfl
    rw [hstep0]
    by_cases hskip : (S0.R.getD u true || (S0.Yin.getD u none).isSome) = true
    · have hrun : (hmIterActive n F fuel S0 u).run (c + 2) = (some S0, c + 5) := by
        simp only [hmIterActive, run_bind, run_rd, hskip, ↓reduceIte, run_opn]
      rw [hrun]
      have hinv0 : HMInv H H' I p X F s S0 :=
        { hinv with
          active_lt := fun x hx => hinv.active_lt x (by rw [hact_tl]; exact List.mem_append_left _ hx),
          sources_covered := fun x hxU hxV => by
            rcases hinv.sources_covered x hxU hxV with ha | hb
            · left; rw [hact_tl, List.mem_append, List.mem_singleton] at ha
              refine ha.resolve_right fun heq => ?_
              have hru_f : S.R.getD u true = false := Bool.eq_false_iff.mpr fun ht => by
                cases x with
                | inl a => exact hxU.1 ((hinv.R_real a).mp (by rw [← heq] at ht; exact ht))
                | inr q => exact hxU.1 ((hinv.R_dummy q.1).mp (by rw [← heq] at ht; exact ht) q.2)
              have hyin_n : S.Yin.getD u none = none := by
                rw [← heq]; exact (hinv.Yin_spec x).2.mpr hxU.2
              change (S.R.getD u true || (S.Yin.getD u none).isSome) = true at hskip
              simp [hru_f, hyin_n] at hskip
            · exact Or.inr hb }
      have hm_drop : mHM n F S0 + 2 = mHM n F S := by
        unfold mHM
        have : aliveReg F S0 = aliveReg F S := rfl
        have : unusedDummy n S0 = unusedDummy n S := rfl
        have : notIrrel n S0 = notIrrel n S := rfl
        have : S0.active.size = active.size := rfl
        have : S0.blocked.size = S.blocked.size := rfl
        omega
      have hphi_drop : phiHM n F S0 + 80 = phiHM n F S := by
        unfold phiHM; have : remInL n S0 = remInL n S := rfl
        have : unRooted n S0 = unRooted n S := rfl
        have : unScannedRoot n F S0 = unScannedRoot n F S := rfl
        have : aliveReg F S0 = aliveReg F S := rfl
        omega
      exact ⟨s, hinv0, by omega, by omega⟩
    · have hru_f : S.R.getD u true = false := by
        cases h : S.R.getD u true with
        | false => rfl
        | true => exfalso; exact hskip (by simp [S0, h])
      have hyin_n : S.Yin.getD u none = none := by
        cases h : S.Yin.getD u none with
        | none => rfl
        | some w => exfalso; exact hskip (by simp [S0, h])
      by_cases hge : n ≤ u
      · let q : Fin n := ⟨u - n, by omega⟩
        have hqu : n + q.val = u := by dsimp only [q]; omega
        have hnot : ¬ ∀ h : q ∈ Qset H' X p, Sum.inr ⟨q, h⟩ ∈ s.R := fun hall => by
          have := (hinv.R_dummy q).mpr hall; rw [hqu, hru_f] at this; cases this
        rw [Classical.not_forall] at hnot
        obtain ⟨hqQ, hq_al⟩ := hnot
        by_cases hy_none : (S0.Y.getD u none).isNone = true
        · have hrun : (hmIterActive n F fuel S0 u).run (c + 2) = (some S0, c + 6) := by
            rw [hmIterActive, run_bind, run_rd]; dsimp only
            rw [run_bind, run_rd]; dsimp only
            rw [if_neg hskip, if_pos hge, run_bind, run_rd]; dsimp only
            rw [if_pos hy_none, run_opn]
          rw [hrun]
          have hYq : s.Y (.inr ⟨q, hqQ⟩) = none := by
            have := hinv.Y_spec (.inr ⟨q, hqQ⟩)
            have hYn : S.Y.getD u none = none := Option.isNone_iff_eq_none.mp hy_none
            rw [enc, Sum.elim_inr, hqu, hYn] at this
            exact Option.map_eq_none_iff.mp this.symm
          have hinv0 : HMInv H H' I p X F s S0 :=
            { hinv with
              active_lt := fun x hx => hinv.active_lt x (by rw [hact_tl]; exact List.mem_append_left _ hx),
              sources_covered := fun x hxU hxV => by
                rcases hinv.sources_covered x hxU hxV with ha | hb
                · left; rw [hact_tl, List.mem_append, List.mem_singleton] at ha
                  refine ha.resolve_right fun heq => ?_
                  have hxq : x = .inr ⟨q, hqQ⟩ := enc_inj (heq.trans hqu.symm)
                  subst hxq; exact hxV ⟨hq_al, hYq⟩
                · exact Or.inr hb }
          have hm_drop : mHM n F S0 + 2 = mHM n F S := by
            unfold mHM
            have : aliveReg F S0 = aliveReg F S := rfl
            have : unusedDummy n S0 = unusedDummy n S := rfl
            have : notIrrel n S0 = notIrrel n S := rfl
            have : S0.active.size = active.size := rfl
            have : S0.blocked.size = S.blocked.size := rfl
            omega
          have hphi_drop : phiHM n F S0 + 80 = phiHM n F S := by
            unfold phiHM; have : remInL n S0 = remInL n S := rfl
            have : unRooted n S0 = unRooted n S := rfl
            have : unScannedRoot n F S0 = unScannedRoot n F S := rfl
            have : aliveReg F S0 = aliveReg F S := rfl
            omega
          exact ⟨s, hinv0, by omega, by omega⟩
        · let S' : HMSt := { S0 with blocked := S0.blocked.push u }
          have hrun : (hmIterActive n F fuel S0 u).run (c + 2) = (some S', c + 6) := by
            rw [hmIterActive, run_bind, run_rd]; dsimp only
            rw [run_bind, run_rd]; dsimp only
            rw [if_neg hskip, if_pos hge, run_bind, run_rd]; dsimp only
            rw [if_neg hy_none, run_bind, run_push]; dsimp only
            rw [run_pure]
          rw [hrun]
          have hinv' : HMInv H H' I p X F s S' :=
            { hinv with
              active_lt := fun x hx => hinv.active_lt x (by rw [hact_tl]; exact List.mem_append_left _ hx),
              blocked_lt := fun x hx => by
                change x ∈ (S.blocked.push u).toList at hx
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                exact hx.elim (hinv.blocked_lt x) (fun h => h ▸ hu_lt),
              sources_covered := fun x hxU hxV => by
                rcases hinv.sources_covered x hxU hxV with ha | hb
                · rw [hact_tl, List.mem_append, List.mem_singleton] at ha
                  rcases ha with ha | rfl
                  · exact Or.inl ha
                  · right; change enc x ∈ (S.blocked.push (enc x)).toList; simp [Array.toList_push]
                · right; change enc x ∈ (S.blocked.push u).toList
                  rw [Array.toList_push]; exact List.mem_append_left _ hb,
              blocked_no_aug := fun x hx a => by
                change enc x ∈ (S.blocked.push u).toList at hx
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | heq
                · exact hinv.blocked_no_aug x hx a
                · have hxq : x = .inr ⟨q, hqQ⟩ := enc_inj (heq.trans hqu.symm)
                  subst hxq; exact no_aug_to_dummy hX hH hinv.reach a ⟨q, hqQ⟩ }
          have hm_drop : mHM n F S' + 1 = mHM n F S := by
            unfold mHM
            have : aliveReg F S' = aliveReg F S := rfl
            have : unusedDummy n S' = unusedDummy n S := rfl
            have : notIrrel n S' = notIrrel n S := rfl
            have h1 : S'.active.size = active.size := rfl
            have h2 : S'.blocked.size = S.blocked.size + 1 := Array.size_push ..
            omega
          have hphi_drop : phiHM n F S' + 40 = phiHM n F S := by
            unfold phiHM; have : remInL n S' = remInL n S := rfl
            have : unRooted n S' = unRooted n S := rfl
            have : unScannedRoot n F S' = unScannedRoot n F S := rfl
            have : aliveReg F S' = aliveReg F S := rfl
            omega
          exact ⟨s, hinv', by omega, by omega⟩
      · let uf : Fin n := ⟨u, by omega⟩
        have hu_al : Sum.inl uf ∉ s.R := fun h => by
          have := (hinv.R_real uf).mpr h; rw [hru_f] at this; cases this
        let L := S.inL.getD u #[]
        let k0 := S.inP.getD u 0
        have hscan := hmScanInL_spec hI hF hX hH hinv hfuel uf hu_al (c + 6)
        dsimp only at hscan
        obtain ⟨k, ck, hscan_eq⟩ : ∃ x y, (whileF fuel k0 (hmScanBody n F S L)).run (c + 6) = (x, y) := ⟨_, _, rfl⟩
        rw [hscan_eq] at hscan; dsimp only at hscan
        obtain ⟨hk0k, hkle, hck, hinv1_pre, hrem1, hm1, hunR1, hunS1, halive1, halive_k, hno_aug_k⟩ := hscan
        let S1_pre : HMSt := { S with inP := S.inP.setIfInBounds u k }
        let S1 : HMSt := { S0 with inP := S0.inP.setIfInBounds u k }
        change HMInv H H' I p X F s S1_pre at hinv1_pre
        change k0 ≤ k at hk0k
        change k ≤ L.size at hkle
        change ck ≤ c + 6 + 7 * (k - k0) + 6 at hck
        change remInL n S1_pre + (k - k0) = remInL n S at hrem1
        change mHM n F S1_pre = mHM n F S at hm1
        change unRooted n S1_pre = unRooted n S at hunR1
        change unScannedRoot n F S1_pre = unScannedRoot n F S at hunS1
        change aliveReg F S1_pre = aliveReg F S at halive1
        have hscan_eq0 : (whileF fuel k0 (hmScanBody n F S0 L)).run (c + 6) = (k, ck) := hscan_eq
        have hstep1 : (hmIterActive n F fuel S0 u).run (c + 2) =
            (if k < L.size then do
              let e ← rd L k 0
              if e < F.M then hmIterStep2a F fuel S1 u e
              else hmIterStep2b n F S1 u e
            else do
              let blocked ← push S1.blocked u
              pure (some { S1 with blocked := blocked })).run (ck + 1) := by
          simp only [hmIterActive, run_bind, run_rd, hskip, ↓reduceIte, hge]
          change (do
            let k ← whileF fuel k0 (hmScanBody n F S0 L)
            let inP ← wr S0.inP u k
            let S1 := { S0 with inP := inP }
            if k < L.size then do
              let e ← rd L k 0
              if e < F.M then hmIterStep2a F fuel S1 u e
              else hmIterStep2b n F S1 u e
            else do
              let blocked ← push S1.blocked u
              pure (some { S1 with blocked := blocked })).run (c + 6) = _
          rw [run_bind, hscan_eq0]; simp only [run_bind, run_wr]; rfl
        rw [hstep1]
        by_cases hk_lt : k < L.size
        · rw [if_pos hk_lt, run_bind, run_rd]; dsimp only
          let e := L.getD k 0
          have he_mem : e ∈ L.toList := getD_mem_toList L k 0 hk_lt
          have hal_t : ((hmAlive n F.M F S e).run 0).1 = true := halive_k hk_lt
          have hal_sp := hmAlive_spec hF hX hH hinv uf e 0 he_mem
          by_cases he_lt : e < F.M
          · rw [if_pos he_lt]
            obtain ⟨_, he_gid, hiff_al, _⟩ := hal_sp.2.1 he_lt
            obtain ⟨he_reg, ha_al⟩ := hiff_al.mp hal_t
            have h2a := hmIter_step2a_spec hI hF hFeq hX hH hinv1_pre (show F.M < fuel by omega) uf active
              hact_tl hact_sz hu_al hyin_n e he_lt he_gid he_reg ha_al (ck + 2)
            obtain ⟨S', s', hres1, _, hinv', hm_drop, hrem_eq, hpot⟩ := h2a
            cases hrun : (hmIterStep2a F fuel S1 u e).run (ck + 2) with
            | mk opt c' =>
              change ((hmIterStep2a F fuel S1 u e).run (ck + 2)).1 = some S' at hres1
              change ((hmIterStep2a F fuel S1 u e).run (ck + 2)).2 +
                5 * unRooted n S' + 5 * unScannedRoot n F S' + 4 * aliveReg F S' ≤ _ at hpot
              rw [hrun] at hres1 hpot; dsimp only at hres1 hpot
              rw [hres1]
              refine ⟨s', hinv', by omega, ?_⟩
              unfold phiHM at *; omega
          · rw [if_neg he_lt]
            obtain ⟨q, hqQ, he_eq, huf_p, hiff_al, _⟩ := hal_sp.2.2 (by omega)
            obtain ⟨hq_al, hYq⟩ := hiff_al.mp hal_t
            have hu_p : u = p.val := congrArg Fin.val huf_p
            have h2b := hmIter_step2b_spec hX hH hinv1_pre active
              (hu_p ▸ hact_tl) hact_sz (huf_p ▸ hu_al) (hu_p ▸ hyin_n) q hqQ hq_al hYq (ck + 2)
            obtain ⟨S', s', hres1, _, hinv', hm_drop, hrem_eq, hunR_eq, hunS_eq, halive_eq, hc'⟩ := h2b
            cases hrun : (hmIterStep2b n F S1 u e).run (ck + 2) with
            | mk opt c' =>
              have hprog_eq : (hmIterStep2b n F S1 u e).run (ck + 2) =
                  (hmIterStep2b n F { S1_pre with active := active } p.val (F.M + q.val)).run (ck + 2) := by
                rw [← he_eq, ← hu_p]
              change ((hmIterStep2b n F { S1_pre with active := active } p.val (F.M + q.val)).run (ck + 2)).1 = some S' at hres1
              change ((hmIterStep2b n F { S1_pre with active := active } p.val (F.M + q.val)).run (ck + 2)).2 ≤ _ at hc'
              rw [← hprog_eq, hrun] at hres1 hc'; dsimp only at hres1 hc'
              rw [hres1]
              refine ⟨s', hinv', by omega, ?_⟩
              unfold phiHM at *; omega
        · rw [if_neg hk_lt]
          let S' : HMSt := { S1 with blocked := S1.blocked.push u }
          have hrun : (do let blocked ← push S1.blocked u; pure (some { S1 with blocked := blocked })).run (ck + 1) =
              (some S', ck + 2) := by
            rw [run_bind, run_push]; dsimp only; rw [run_pure]
          rw [hrun]
          have hk_eq : k = L.size := by omega
          have hinv' : HMInv H H' I p X F s S' :=
            { hinv1_pre with
              active_lt := fun x hx => hinv.active_lt x (by rw [hact_tl]; exact List.mem_append_left _ hx),
              blocked_lt := fun x hx => by
                change x ∈ (S.blocked.push u).toList at hx
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                exact hx.elim (hinv.blocked_lt x) (fun h => h ▸ hu_lt),
              sources_covered := fun x hxU hxV => by
                rcases hinv.sources_covered x hxU hxV with ha | hb
                · rw [hact_tl, List.mem_append, List.mem_singleton] at ha
                  rcases ha with ha | rfl
                  · exact Or.inl ha
                  · right; change enc x ∈ (S.blocked.push (enc x)).toList; simp [Array.toList_push]
                · right; change enc x ∈ (S.blocked.push u).toList
                  rw [Array.toList_push]; exact List.mem_append_left _ hb,
              blocked_no_aug := fun x hx a => by
                change enc x ∈ (S.blocked.push u).toList at hx
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | heq
                · exact hinv.blocked_no_aug x hx a
                · have hxu : x = .inl uf := enc_inj heq
                  subst hxu; exact hno_aug_k hk_eq a }
          have hm_drop : mHM n F S' + 1 = mHM n F S := by
            unfold mHM at hm1 ⊢
            have h1 : aliveReg F S' = aliveReg F S1_pre := rfl
            have h2 : unusedDummy n S' = unusedDummy n S1_pre := rfl
            have h3 : notIrrel n S' = notIrrel n S1_pre := rfl
            have h4 : S'.active.size = active.size := rfl
            have h5 : S'.blocked.size = S.blocked.size + 1 := Array.size_push ..
            have h6 : S1_pre.active.size = S.active.size := rfl
            have h7 : S1_pre.blocked.size = S.blocked.size := rfl
            omega
          have hrem_eq : remInL n S' = remInL n S1_pre := rfl
          have hunR_eq : unRooted n S' = unRooted n S1_pre := rfl
          have hunS_eq : unScannedRoot n F S' = unScannedRoot n F S1_pre := rfl
          have halive_eq : aliveReg F S' = aliveReg F S1_pre := rfl
          refine ⟨s, hinv', by omega, ?_⟩
          unfold phiHM at *; omega
  | none =>
    have hact_empty : S.active = #[] := by
      have := (back?_none_iff S.active).mp htop
      cases hA : S.active with | mk l => rw [hA] at this; simp at this; subst this; rfl
    cases htop2 : S.blocked.back? with
    | none =>
      have hblk_empty : S.blocked = #[] := by
        have := (back?_none_iff S.blocked).mp htop2
        cases hB : S.blocked with | mk l => rw [hB] at this; simp at this; subst this; rfl
      have hrun : (hmIter n F fuel S).run (c + 1) = (none, c + 3) := by
        rw [hmIter, run_bind, run_pop, htop]; dsimp only
        rw [run_bind, run_pop, htop2]; dsimp only
        rw [run_pure]
      rw [hrun]
      refine ⟨?_, le_rfl⟩
      classical
      apply sub_sources_eq_sinks_of_subset hsub
      intro x hxU
      by_contra hxV
      rcases hinv.sources_covered x hxU hxV with ha | hb
      · rw [hact_empty] at ha; simp at ha
      · rw [hblk_empty] at hb; simp at hb
    | some u =>
      let blocked := S.blocked.pop
      have hblk_tl : S.blocked.toList = blocked.toList ++ [u] := back?_some_toList S.blocked u htop2
      have hblk_sz : blocked.size + 1 = S.blocked.size := pop_size_of_back?_some S.blocked u htop2
      let S0 : HMSt := { S with blocked := blocked }
      have hstep0 : (hmIter n F fuel S).run (c + 1) = (hmIterBlocked S0 u).run (c + 3) := by
        rw [hmIter, run_bind, run_pop, htop]; dsimp only
        rw [run_bind, run_pop, htop2]; rfl
      rw [hstep0]
      cases hy : S0.Y.getD u none with
      | none =>
        have hrun : (hmIterBlocked S0 u).run (c + 3) = (some S0, c + 7) := by
          simp only [hmIterBlocked, run_bind, run_rd, hy, run_opn]
        rw [hrun]
        have hinv0 : HMInv H H' I p X F s S0 :=
          { hinv with
            blocked_lt := fun x hx => hinv.blocked_lt x (by rw [hblk_tl]; exact List.mem_append_left _ hx),
            sources_covered := fun x hxU hxV => by
              rcases hinv.sources_covered x hxU hxV with ha | hb
              · exact Or.inl ha
              · right; rw [hblk_tl, List.mem_append, List.mem_singleton] at hb
                refine hb.resolve_right fun heq => ?_
                have hYx : s.Y x = none := by
                  have := hinv.Y_spec x; rw [heq] at this
                  change S.Y.getD u none = none at hy
                  rw [hy] at this; exact Option.map_eq_none_iff.mp this.symm
                exact hxV ⟨hxU.1, hYx⟩,
            blocked_no_aug := fun x hx => hinv.blocked_no_aug x (by rw [hblk_tl]; exact List.mem_append_left _ hx) }
        have hm_drop : mHM n F S0 + 1 = mHM n F S := by
          unfold mHM
          have : aliveReg F S0 = aliveReg F S := rfl
          have : unusedDummy n S0 = unusedDummy n S := rfl
          have : notIrrel n S0 = notIrrel n S := rfl
          have : S0.active.size = S.active.size := rfl
          have : S0.blocked.size = blocked.size := rfl
          omega
        have hphi_drop : phiHM n F S0 + 40 = phiHM n F S := by
          unfold phiHM; have : remInL n S0 = remInL n S := rfl
          have : unRooted n S0 = unRooted n S := rfl
          have : unScannedRoot n F S0 = unScannedRoot n F S := rfl
          have : aliveReg F S0 = aliveReg F S := rfl
          omega
        exact ⟨s, hinv0, by omega, by omega⟩
      | some u' =>
        by_cases hskip : (S0.R.getD u true || (S0.Yin.getD u none).isSome) = true
        · have hrun : (hmIterBlocked S0 u).run (c + 3) = (some S0, c + 7) := by
            simp only [hmIterBlocked, run_bind, run_rd, hy, hskip, ↓reduceIte, run_opn]
          rw [hrun]
          have hinv0 : HMInv H H' I p X F s S0 :=
            { hinv with
              blocked_lt := fun x hx => hinv.blocked_lt x (by rw [hblk_tl]; exact List.mem_append_left _ hx),
              sources_covered := fun x hxU hxV => by
                rcases hinv.sources_covered x hxU hxV with ha | hb
                · exact Or.inl ha
                · right; rw [hblk_tl, List.mem_append, List.mem_singleton] at hb
                  refine hb.resolve_right fun heq => ?_
                  have hru_f : S.R.getD u true = false := Bool.eq_false_iff.mpr fun ht => by
                    cases x with
                    | inl a => exact hxU.1 ((hinv.R_real a).mp (by rw [← heq] at ht; exact ht))
                    | inr q => exact hxU.1 ((hinv.R_dummy q.1).mp (by rw [← heq] at ht; exact ht) q.2)
                  have hyin_n : S.Yin.getD u none = none := by
                    rw [← heq]; exact (hinv.Yin_spec x).2.mpr hxU.2
                  change (S.R.getD u true || (S.Yin.getD u none).isSome) = true at hskip
                  simp [hru_f, hyin_n] at hskip,
              blocked_no_aug := fun x hx => hinv.blocked_no_aug x (by rw [hblk_tl]; exact List.mem_append_left _ hx) }
          have hm_drop : mHM n F S0 + 1 = mHM n F S := by
            unfold mHM
            have : aliveReg F S0 = aliveReg F S := rfl
            have : unusedDummy n S0 = unusedDummy n S := rfl
            have : notIrrel n S0 = notIrrel n S := rfl
            have : S0.active.size = S.active.size := rfl
            have : S0.blocked.size = blocked.size := rfl
            omega
          have hphi_drop : phiHM n F S0 + 40 = phiHM n F S := by
            unfold phiHM; have : remInL n S0 = remInL n S := rfl
            have : unRooted n S0 = unRooted n S := rfl
            have : unScannedRoot n F S0 = unScannedRoot n F S := rfl
            have : aliveReg F S0 = aliveReg F S := rfl
            omega
          exact ⟨s, hinv0, by omega, by omega⟩
        · have hru_f : S.R.getD u true = false := by
            cases h : S.R.getD u true with
            | false => rfl
            | true => exfalso; exact hskip (by simp [S0, h])
          have hyin_n : S.Yin.getD u none = none := by
            cases h : S.Yin.getD u none with
            | none => rfl
            | some w => exfalso; exact hskip (by simp [S0, h])
          have h3 := hmIter_step3_spec hX hH hinv hact_empty u u' blocked hblk_tl hblk_sz hru_f hyin_n hy (c + 6)
          obtain ⟨S', s', hres1, _, hinv', hm_drop, hrem_eq, hunR_eq, hunS_eq, halive_eq, hc'⟩ := h3
          have hstep3_eq : (hmIterBlocked S0 u).run (c + 3) = (hmIterStep3 S0 u u').run (c + 6) := by
            simp only [hmIterBlocked, run_bind, run_rd, hy, hskip]; rfl
          rw [hstep3_eq]
          cases hrun : (hmIterStep3 S0 u u').run (c + 6) with
          | mk opt c' =>
            change ((hmIterStep3 S0 u u').run (c + 6)).1 = some S' at hres1
            change ((hmIterStep3 S0 u u').run (c + 6)).2 ≤ _ at hc'
            rw [hrun] at hres1 hc'; dsimp only at hres1 hc'
            rw [hres1]
            refine ⟨s', hinv', by omega, ?_⟩
            unfold phiHM at *; omega

/-! ### Part 4: `hmMain_spec`, `hmImproveProg_spec`, and `lemma_4` -/

private lemma validFlat_of_preprocess0 {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (hI : Represents I H) :
    let res := (preprocess I).run 0
    ValidFlat H I res.1 ∧ res.2 ≤ 20 * I.size + 1 := by
  have h := preprocess_spec n H I 0 hI
  dsimp only at h
  obtain ⟨_, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩, by omega⟩

private lemma hmMain_spec {n : ℕ} (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
    (X : Equiv.Perm (Fin n))
    (hI : Represents I H) (hI' : Represents I' H') (hX : H.IsCore X) (hH : IsPImprovement p H H') :
    let res := (hmMain I I' X p).run 0
    let F := res.1.1
    let S := res.1.2
    F = ((preprocess I).run 0).1 ∧
    ValidFlat H I F ∧
    res.2 ≤ 800 * I.size + 10 ∧
    ∃ s : HMState (Qset H' X p), HMInv H H' I p X F s S ∧ s.IsTerminal := by
  obtain ⟨F, c_pp, hpp_eq⟩ : ∃ x y, (preprocess I).run 0 = (x, y) := ⟨_, _, rfl⟩
  have ⟨hF, hc_pp⟩ := validFlat_of_preprocess0 H I hI
  rw [hpp_eq] at hF hc_pp; dsimp only at hF hc_pp
  have hFeq : F = ((preprocess I).run 0).1 := by rw [hpp_eq]
  have hn_le_M : n ≤ F.M := card_le_M hI hF
  have hM_le_sz : F.M ≤ I.size := by have := hF.size_eq; omega
  let fuel := fuelOf I
  have hfuel_M : F.M < fuel := by simp [fuel, fuelOf]; omega
  have hfuel_Mn : F.M + n < fuel := by simp [fuel, fuelOf]; omega
  let c_alloc := c_pp + 14 * n + 3 * F.M
  have hinit := hmMain_init_spec n H H' I I' p X fuel c_alloc hI hI' hX hH (hFeq ▸ hfuel_M)
  dsimp only at hinit
  rw [← hFeq] at hinit
  let pos0 := Array.replicate n 0
  let mem0 := Array.replicate n 0
  let mark0 := Array.replicate n 0
  let vis0 := Array.replicate F.M false
  let S0 : HMSt :=
    { inQ := Array.replicate n false, Y := Array.replicate (2 * n) none,
      Yin := Array.replicate (2 * n) none, R := Array.replicate (2 * n) false,
      inReg := Array.replicate F.M false, cnt := Array.replicate F.M 0,
      rootN := Array.replicate n none, vroot := Array.replicate n #[],
      inL := Array.replicate n #[], inP := Array.replicate n 0,
      active := #[], blocked := #[] }
  let initProg : Prog HMSt := do
    let (_, _, _, _, S) ← forL (List.finRange n) (pos0, mem0, mark0, vis0, S0)
      fun (pos, mem, mark, vis, S) a => hmInitAgent I I' X p F fuel pos mem mark vis S a
    forL (List.finRange n) S fun S a => do
      let q ← rd S.inQ a.val false
      let xa ← opn 1 (X a).val
      if q then
        let Y ← wr S.Y a.val (some (n + a.val))
        let Yin ← wr S.Yin (n + a.val) (some a.val)
        let active ← push S.active xa
        let inL ← pushAt S.inL p.val (F.M + a.val)
        pure { S with Y := Y, Yin := Yin, active := active, inL := inL }
      else
        let Y ← wr S.Y a.val (some xa)
        let Yin ← wr S.Yin xa (some a.val)
        let R ← wr S.R (n + a.val) true
        pure { S with Y := Y, Yin := Yin, R := R }
  obtain ⟨S_init, c_init, hinit_eq⟩ : ∃ x y, initProg.run c_alloc = (x, y) := ⟨_, _, rfl⟩
  rw [hinit_eq] at hinit; dsimp only at hinit
  obtain ⟨hc_init, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hm0_le, hphi0_le⟩ := hinit
  have hinv0 : HMInv H H' I p X F (hmInit X (Qset H' X p)) S_init :=
    ⟨Relation.ReflTransGen.refl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩
  have hm0_lt_fuel : mHM n F S_init < fuel := by
    have : mHM n F S_init ≤ 3 * F.M + 13 * n := hm0_le
    simp only [fuel, fuelOf]; omega
  have hW := whileF_ind
    (fun m S c => m = mHM n F S ∧ c + phiHM n F S ≤ c_init + phiHM n F S_init ∧
      ∃ s : HMState (Qset H' X p), HMInv H H' I p X F s S)
    (fun S c => c ≤ c_init + phiHM n F S_init + 3 ∧
      ∃ s : HMState (Qset H' X p), HMInv H H' I p X F s S ∧ s.IsTerminal)
    (hmIter n F fuel)
    (fun m S c ⟨hm, hpot, s, hinv⟩ => by
      have hsp := hmIter_spec hI hF hFeq hX hH hfuel_Mn hinv c
      cases hrun : (hmIter n F fuel S).run (c + 1) with
      | mk opt c' =>
        rw [hrun] at hsp
        cases opt with
        | none => exact ⟨by omega, s, hinv, hsp.1⟩
        | some S' =>
          obtain ⟨s', hinv', hm_lt, hpot'⟩ := hsp
          exact ⟨mHM n F S', by omega, rfl, by omega, s', hinv'⟩)
    fuel (mHM n F S_init) S_init c_init hm0_lt_fuel ⟨rfl, le_rfl, hmInit X (Qset H' X p), hinv0⟩
  obtain ⟨S_fin, c_fin, hW_eq⟩ : ∃ x y, (whileF fuel S_init (hmIter n F fuel)).run c_init = (x, y) := ⟨_, _, rfl⟩
  rw [hW_eq] at hW; dsimp only at hW
  have hfull : (hmMain I I' X p).run 0 = ((F, S_fin), c_fin) := by
    rw [hmMain, run_bind, hpp_eq]; dsimp only
    simp only [run_bind, run_alloc]
    have hcost_alloc :
        c_pp + n + n + n + F.M + n + 2 * n + 2 * n + 2 * n + F.M + F.M + n + n + n + n = c_alloc := by
      dsimp only [c_alloc]; omega
    rw [hcost_alloc]
    change (do
      let S ← initProg
      let S ← whileF fuel S (hmIter n F fuel)
      pure (F, S)).run c_alloc = _
    rw [run_bind, hinit_eq]; dsimp only
    rw [run_bind, hW_eq, run_pure]
  dsimp only; rw [hfull]; dsimp only
  have hphi0_b : phiHM n F S_init ≤ 680 * I.size := hphi0_le
  have hc_fin_le : c_fin ≤ c_init + 680 * I.size + 3 :=
    Nat.le_trans hW.1 (Nat.add_le_add_right (Nat.add_le_add_left hphi0_b c_init) 3)
  refine ⟨hFeq, hF, by omega, hW.2⟩

private lemma market_restrict_eq {n : ℕ} {H H' : Market (Fin n)} {p : Fin n}
    (hH : IsPImprovement p H H') {S : Set (Fin n)} (hpS : p ∉ S) :
    H.restrict S = H'.restrict S := by
  have hlt : (H.restrict S).lt = (H'.restrict S).lt := by
    funext a b c
    exact propext ((imp_props hH).2.1 a.1 b.1 c.1 (fun h => hpS (h ▸ b.2)) (fun h => hpS (h ▸ c.2))).symm
  cases h1 : H.restrict S with
  | mk lt1 ord1 =>
    cases h2 : H'.restrict S with
    | mk lt2 ord2 =>
      rw [h1, h2] at hlt; dsimp only at hlt
      subst hlt; rfl

private lemma inW_range_spec {n : ℕ} (S : HMSt) (hRs : S.R.size = 2 * n) (c0 : ℕ) :
    let res := (forL (List.range n) (Array.replicate n false) fun inW a => do
      let r ← rd S.R a false
      wr inW a r).run c0
    res.1.size = n ∧ res.2 ≤ c0 + 3 * n ∧
    ∀ a : Fin n, res.1.getD a.val false = S.R.getD a.val true := by
  have hL := forL_ind (List.range n) (Array.replicate n false) c0
    (fun inW a => do let r ← rd S.R a false; wr inW a r)
    (fun pre _ inW c =>
      inW.size = n ∧ c ≤ c0 + 3 * pre.length ∧
      ∀ i < n, inW.getD i false = if i < pre.length then S.R.getD i true else false)
    ⟨by simp, by simp, fun i hi => by simp [Array.getD, hi]⟩
    (fun pre a suf inW c hpre ⟨hsz, hc, hget⟩ => by
      have hpa : pre.length = a := by
        have hlen := congrArg List.length hpre
        have hget_l : (List.range n)[pre.length]? = some a := by
          rw [← hpre]; simp
        have hlt : pre.length < n := by
          have : (pre ++ a :: suf).length = n := by rw [hpre]; simp
          simp at this; omega
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_range] at hget_l
        exact Option.some.inj hget_l
      have ha_lt : a < n := by
        have : (pre ++ a :: suf).length = n := by rw [hpre]; simp
        simp at this; omega
      have hrun : (do let r ← rd S.R a false; wr inW a r).run (c + 1) =
          (inW.setIfInBounds a (S.R.getD a false), c + 3) := by
        simp only [run_bind, run_rd, run_wr]
      rw [hrun]; dsimp only
      refine ⟨by simp [hsz], by simp; omega, fun i hi => ?_⟩
      rw [getD_setIfInBounds]
      by_cases hia : i = a
      · subst hia; simp only [hsz, ha_lt, and_self, ↓reduceIte, List.length_append,
          List.length_singleton, hpa, Nat.lt_add_one]
        exact getD_eq_of_lt S.R i (by omega) false true
      · simp only [hia, false_and, ↓reduceIte, List.length_append, List.length_singleton, hpa]
        rw [hget i hi, hpa]
        by_cases hlt : i < a
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)])
  obtain ⟨hsz, hc, hget⟩ := hL
  refine ⟨hsz, by simpa using hc, fun a => by
    have := hget a.val a.isLt
    simpa [a.isLt] using this⟩

private lemma inW_finRange_spec {n : ℕ} (w : Fin n → Bool) (c0 : ℕ) :
    let res := (forL (List.finRange n) (Array.replicate n false) fun inW a => wr inW a.val (w a)).run c0
    res.1.size = n ∧ ∀ a : Fin n, res.1.getD a.val false = w a := by
  have hL := forL_ind (List.finRange n) (Array.replicate n false) c0
    (fun inW a => wr inW a.val (w a))
    (fun pre _ inW _ =>
      inW.size = n ∧
      ∀ a : Fin n, inW.getD a.val false = if a.val < pre.length then w a else false)
    ⟨by simp, fun a => by simp [Array.getD, a.isLt]⟩
    (fun pre a suf inW c hpre ⟨hsz, hget⟩ => by
      have hpa : pre.length = a.val := by
        have hlen : (pre ++ a :: suf).length = n := by rw [hpre]; simp
        have hlt : pre.length < n := by simp at hlen; omega
        have hget_l : (List.finRange n)[pre.length]? = some a := by rw [← hpre]; simp
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_finRange] at hget_l
        exact congrArg Fin.val (Option.some.inj hget_l)
      rw [run_wr]; dsimp only
      refine ⟨by simp [hsz], fun b => ?_⟩
      rw [getD_setIfInBounds]
      by_cases hba : b = a
      · subst hba; simp [hsz, b.isLt, hpa]
      · have hne : b.val ≠ a.val := Fin.val_ne_of_ne hba
        simp only [hne, false_and, ↓reduceIte, List.length_append, List.length_singleton, hpa]
        rw [hget b, hpa]
        by_cases hlt : b.val < a.val
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)])
  exact ⟨hL.1, fun a => by simpa [a.isLt] using hL.2 a⟩

private abbrev hmOutBody {n : ℕ} (S : HMSt) (XR : Array ℕ) (p : Fin n) (out : Array ℕ) (a : ℕ) :
    Prog (Array ℕ) := do
  let r ← rd S.R a false
  if r then
    let b ← rd XR a 0
    wr out a b
  else
    let y ← rd S.Y a none
    match y with
    | some b => if n ≤ b then wr out a p.val else wr out a b
    | none => wr out a a

private lemma out_range_spec {n : ℕ} (S : HMSt) (XR : Array ℕ) (p : Fin n) (c0 : ℕ) :
    let res := (forL (List.range n) (Array.replicate n 0) (hmOutBody S XR p)).run c0
    res.1.size = n ∧ res.2 ≤ c0 + 4 * n ∧
    ∀ a : Fin n, res.1.getD a.val 0 =
      if S.R.getD a.val false then XR.getD a.val 0
      else match S.Y.getD a.val none with
        | some b => if n ≤ b then p.val else b
        | none => a.val := by
  let valOf (a : ℕ) : ℕ :=
    if S.R.getD a false then XR.getD a 0
    else match S.Y.getD a none with
      | some b => if n ≤ b then p.val else b
      | none => a
  have hL := forL_ind (List.range n) (Array.replicate n 0) c0 (hmOutBody S XR p)
    (fun pre _ out c =>
      out.size = n ∧ c ≤ c0 + 4 * pre.length ∧
      ∀ i < n, out.getD i 0 = if i < pre.length then valOf i else 0)
    ⟨by simp, by simp, fun i hi => by simp [Array.getD, hi]⟩
    (fun pre a suf out c hpre ⟨hsz, hc, hget⟩ => by
      have hpa : pre.length = a := by
        have hlen : (pre ++ a :: suf).length = n := by rw [hpre]; simp
        have hlt : pre.length < n := by simp at hlen; omega
        have hget_l : (List.range n)[pre.length]? = some a := by rw [← hpre]; simp
        rw [List.getElem?_eq_getElem (by simp [hlt]), List.getElem_range] at hget_l
        exact Option.some.inj hget_l
      have ha_lt : a < n := by
        have : (pre ++ a :: suf).length = n := by rw [hpre]; simp
        simp at this; omega
      have hrun : (hmOutBody S XR p out a).run (c + 1) = (out.setIfInBounds a (valOf a), c + 4) := by
        rw [hmOutBody, run_bind, run_rd]; dsimp only
        dsimp only [valOf]
        cases hr : S.R.getD a false with
        | true =>
          rw [if_pos rfl, run_bind, run_rd]; dsimp only
          rw [run_wr]; exact Prod.ext (by simp) (by omega)
        | false =>
          rw [if_neg Bool.false_ne_true, run_bind, run_rd]; dsimp only
          cases hy : S.Y.getD a none with
          | none => rw [run_wr]; exact Prod.ext (by simp) (by omega)
          | some b => by_cases hnb : n ≤ b <;> simp only [hnb, ↓reduceIte, run_wr] <;> exact Prod.ext (by simp) (by omega)
      rw [hrun]; dsimp only
      refine ⟨by simp [hsz], by simp; omega, fun i hi => ?_⟩
      rw [getD_setIfInBounds]
      by_cases hia : i = a
      · subst hia; simp [hsz, ha_lt, hpa]
      · simp only [hia, false_and, ↓reduceIte, List.length_append, List.length_singleton, hpa]
        rw [hget i hi, hpa]
        by_cases hlt : i < a
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)])
  exact ⟨hL.1, by simpa using hL.2.1, fun a => by simpa [a.isLt, valOf] using hL.2.2 a.val a.isLt⟩

lemma hmImproveProg_spec :
    ∃ C : ℕ, ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      ((hmImproveProg I I' X p).run 0).2 ≤ C * I.size ∧
      ∃ s : HMState (Qset H' X p), HMReachable H' X p (Qset H' X p) s ∧ s.IsTerminal ∧
        ∃ XR : Equiv.Perm s.RN, (H'.restrict s.RN).IsCore XR ∧
          s.IsOutput p XR ((hmImproveProg I I' X p).run' 0) := by
  obtain ⟨C_ttc, hC_ttc⟩ := ttc_linear_time
  refine ⟨900 + 2 * C_ttc, fun n H H' I I' p X hI hI' hX hH => ?_⟩
  have hmain := hmMain_spec H H' I I' p X hI hI' hX hH
  obtain ⟨⟨F, S⟩, c_main, hmain_eq⟩ : ∃ x y, (hmMain I I' X p).run 0 = (x, y) := ⟨⟨_, _⟩, _, rfl⟩
  rw [hmain_eq] at hmain; dsimp only at hmain
  obtain ⟨hFeq, hF, hc_main, s, hinv, hterm⟩ := hmain
  have hn_le_M : n ≤ F.M := card_le_M hI hF
  have hM_le_sz : F.M ≤ I.size := by have := hF.size_eq; omega
  have hsz_pos : 1 ≤ I.size := by have := p.isLt; omega
  -- Step 1: `inW` in `hmImproveProg`
  obtain ⟨inW, c_inW, hinW_eq⟩ : ∃ x y, (forL (List.range n) (Array.replicate n false) fun inW a => do
      let r ← rd S.R a false; wr inW a r).run (c_main + n) = (x, y) := ⟨_, _, rfl⟩
  have hinW_sp := inW_range_spec S hinv.R_size (c_main + n)
  rw [hinW_eq] at hinW_sp; dsimp only at hinW_sp
  obtain ⟨hinW_sz, hc_inW, hinW_get⟩ := hinW_sp
  -- Step 2: match with `ttcProg` on `W = s.RN`
  let W : Finset (Fin n) := Finset.univ.filter (fun a : Fin n => S.R.getD a.val true = true)
  let w : Fin n → Bool := fun b => decide (b ∈ W)
  have hw_eq : ∀ a : Fin n, w a = S.R.getD a.val true := fun a => by
    simp [w, W]
  have hW_set : (W : Set (Fin n)) = s.RN := by
    ext a; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, W, HMState.RN]
    exact hinv.R_real a
  obtain ⟨F_t, c_pp_t, hpp_t⟩ : ∃ x y, (preprocess I).run 0 = (x, y) := ⟨_, _, rfl⟩
  have hFt_eq : F_t = F := by rw [hFeq, hpp_t]
  obtain ⟨inW_t, c_inW_t, hinW_t_eq⟩ : ∃ x y,
      (forL (List.finRange n) (Array.replicate n false) fun inW a => wr inW a.val (w a)).run (c_pp_t + n) = (x, y) :=
    ⟨_, _, rfl⟩
  have hinW_t_sp := inW_finRange_spec w (c_pp_t + n)
  rw [hinW_t_eq] at hinW_t_sp; dsimp only at hinW_t_sp
  have hinW_same : inW = inW_t := by
    apply Array.ext
    · rw [hinW_sz, hinW_t_sp.1]
    · intro i hi1 hi2
      have hi_n : i < n := by omega
      have h1 : inW[i] = inW.getD i false := by simp [Array.getD, hi1]
      have h2 : inW_t[i] = inW_t.getD i false := by simp [Array.getD, hi2]
      rw [h1, h2, hinW_get ⟨i, hi_n⟩, hinW_t_sp.2 ⟨i, hi_n⟩, hw_eq ⟨i, hi_n⟩]
  -- Step 3: `ttcCore` shift-invariance
  obtain ⟨XR, c_ttc0, httc0_eq⟩ : ∃ x y, (ttcCore n F (fuelOf I) inW).run 0 = (x, y) := ⟨_, _, rfl⟩
  have httc_hm : (ttcCore n F (fuelOf I) inW).run c_inW = (XR, c_ttc0 + c_inW) := by
    rw [shiftInv_ttcCore n F (fuelOf I) inW c_inW, httc0_eq]
  have httc_prog_run : (ttcProg I w).run 0 =
      ((fun a : Fin n => if h : XR.getD a.val 0 < n then ⟨XR.getD a.val 0, h⟩ else a),
        c_ttc0 + c_inW_t + n) := by
    rw [ttcProg, run_bind, hpp_t]; dsimp only
    rw [run_bind, run_alloc]; dsimp only
    rw [run_bind, hinW_t_eq]; dsimp only
    rw [run_bind, hFt_eq, ← hinW_same, shiftInv_ttcCore n F (fuelOf I) inW c_inW_t, httc0_eq]; dsimp only
    rw [readOut, run_bind, run_tick, run_pure]
  have httc_cost_le : c_ttc0 ≤ C_ttc * (I.size + 1) := by
    have hlt := hC_ttc n H I W hI
    change ((ttcProg I w).run 0).2 ≤ _ at hlt
    rw [httc_prog_run] at hlt; dsimp only at hlt; omega
  -- Step 4: `out` and `readOut`
  obtain ⟨out, c_out, hout_eq⟩ : ∃ x y,
      (forL (List.range n) (Array.replicate n 0) (hmOutBody S XR p)).run (c_ttc0 + c_inW + n) = (x, y) :=
    ⟨_, _, rfl⟩
  have hout_sp := out_range_spec S XR p (c_ttc0 + c_inW + n)
  rw [hout_eq] at hout_sp; dsimp only at hout_sp
  obtain ⟨hout_sz, hc_out, hout_get⟩ := hout_sp
  have hfull : (hmImproveProg I I' X p).run 0 =
      ((fun a : Fin n => if h : out.getD a.val 0 < n then ⟨out.getD a.val 0, h⟩ else a),
        c_out + n) := by
    rw [hmImproveProg, run_bind, hmain_eq]; dsimp only
    rw [run_bind, run_alloc]; dsimp only
    rw [run_bind, hinW_eq]; dsimp only
    rw [run_bind, httc_hm]; dsimp only
    rw [run_bind, run_alloc]; dsimp only
    rw [run_bind]
    have hout_eq' : (forL (List.range n) (Array.replicate n 0) (hmOutBody S XR p)).run (c_ttc0 + c_inW + n) =
        (out, c_out) := hout_eq
    erw [hout_eq']; dsimp only
    rw [readOut, run_bind, run_tick, run_pure]
  have hrun'_eq : (hmImproveProg I I' X p).run' 0 =
      fun a : Fin n => if h : out.getD a.val 0 < n then ⟨out.getD a.val 0, h⟩ else a := by
    rw [run'_eq_fst, hfull]
  -- Step 5: assemble cost and correctness
  refine ⟨?_, ?_⟩
  · rw [hfull]; dsimp only
    have hmul : C_ttc * (I.size + 1) ≤ 2 * C_ttc * I.size := by
      have : I.size + 1 ≤ 2 * I.size := by omega
      calc C_ttc * (I.size + 1) ≤ C_ttc * (2 * I.size) := Nat.mul_le_mul_left C_ttc this
        _ = 2 * C_ttc * I.size := by ring
    calc c_out + n ≤ c_ttc0 + c_inW + 6 * n := by omega
      _ ≤ C_ttc * (I.size + 1) + (c_main + 4 * n) + 6 * n := by omega
      _ ≤ 2 * C_ttc * I.size + (800 * I.size + 10) + 10 * I.size := by omega
      _ ≤ (900 + 2 * C_ttc) * I.size := by nlinarith
  · obtain ⟨XW, hXW_eq, hXW_core⟩ := ttc_core.{0}.2 n H I W hI
    have hp_not_RN : p ∉ s.RN :=
      (p_not_irrelevant H H' p X hX hH _ (Qset_isQChoice H H' X p)).1 s hinv.reach
    let eRN : (W : Set (Fin n)) ≃ s.RN := Equiv.setCongr hW_set
    let XR_perm : Equiv.Perm s.RN := eRN.symm.trans (XW.trans eRN)
    have hXR_core : (H'.restrict s.RN).IsCore XR_perm := by
      rw [← market_restrict_eq hH hp_not_RN]
      have hcore_eq : ∀ (S1 S2 : Set (Fin n)) (h : S1 = S2) (P : Equiv.Perm S1),
          (H.restrict S1).IsCore P →
          (H.restrict S2).IsCore ((Equiv.setCongr h).symm.trans (P.trans (Equiv.setCongr h))) := by
        rintro S1 _ rfl P hP
        have heq : (Equiv.setCongr (rfl : S1 = S1)).symm.trans (P.trans (Equiv.setCongr rfl)) = P := by
          ext x; rfl
        rw [heq]; exact hP
      exact hcore_eq (W : Set (Fin n)) s.RN hW_set XW hXW_core
    refine ⟨s, hinv.reach, hterm, XR_perm, hXR_core, ?_, ?_⟩
    · intro a ha
      rw [hrun'_eq]; dsimp only; rw [hout_get a]
      have hRa : S.R.getD a.val false = true := by
        rw [getD_eq_of_lt S.R a.val (by rw [hinv.R_size]; omega) false true]
        exact (hinv.R_real a).mpr ha
      rw [if_pos hRa]
      have haW : a ∈ (W : Set (Fin n)) := hW_set.symm ▸ ha
      have httc_a := hXW_eq ⟨a, haW⟩
      have httc_run' : (ttcProg I w).run' 0 a =
          if h : XR.getD a.val 0 < n then ⟨XR.getD a.val 0, h⟩ else a := by
        rw [run'_eq_fst, httc_prog_run]
      rw [← httc_run']
      exact httc_a
    · intro a b ha hYa
      rw [hrun'_eq]; dsimp only; rw [hout_get a]
      have hRa : S.R.getD a.val false = false := by
        rw [getD_eq_of_lt S.R a.val (by rw [hinv.R_size]; omega) false true]
        exact Bool.eq_false_iff.mpr fun ht => ha ((hinv.R_real a).mp ht)
      simp only [hRa, Bool.false_eq_true, ↓reduceIte]
      have hSYa : S.Y.getD a.val none = some (enc b) := by
        simpa [enc] using (hinv.Y_spec (.inl a)).trans (by rw [hYa]; rfl)
      rw [hSYa]
      cases b with
      | inl c =>
        have hlt : ¬ (n ≤ c.val) := by have := c.isLt; omega
        simp [enc, hlt, c.isLt, tildeIota]
      | inr q =>
        have hge : n ≤ n + q.1.val := by omega
        simp [enc, hge, p.isLt, tildeIota]

end Lemma4Proof

theorem solution :
    ∃ C : ℕ, ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      ((hmImproveProg I I' X p).run 0).2 ≤ C * I.size ∧
      ∃ s : HMState (Qset H' X p), HMReachable H' X p (Qset H' X p) s ∧ s.IsTerminal ∧
        ∃ XR : Equiv.Perm s.RN, (H'.restrict s.RN).IsCore XR ∧
          s.IsOutput p XR ((hmImproveProg I I' X p).run' 0) :=
  Lemma4Proof.hmImproveProg_spec
