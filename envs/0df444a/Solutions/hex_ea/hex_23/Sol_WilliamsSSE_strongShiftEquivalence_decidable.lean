-- Prove2me | solution 1 for WilliamsSSE.strongShiftEquivalence_decidable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-17T12:50:37.246726+00:00
-- url     : https://prove2.me/submissions/63a46f2a-bad4-4e94-bd6f-1f7edfd79416
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8b.hex_fc.Def_WilliamsSSE_Words
import Theorems.hex_e1.hex_ef.Thm_OpenProblems_QEDE206_claim
import Mathlib.Computability.RE

set_option autoImplicit false

namespace WilliamsSSE.Checks

/-- An actual row-major list for every rectangle, including empty rectangles. -/
def flatten {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) : List ℕ :=
  List.ofFn fun k : Fin (m * n) =>
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem rectangle_flatten {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℕ) :
    rectangle m n (flatten A) = A := by
  ext i j
  have he : i.val * n + j.val = (finProdFinEquiv (i, j)).val := by
    change i.val * n + j.val = j.val + n * i.val
    rw [Nat.mul_comm, Nat.add_comm]
  change (flatten A).getD (i.val * n + j.val) 0 = A i j
  rw [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (by simpa [flatten] using (finProdFinEquiv (i, j)).isLt)]
  simp only [flatten, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply, Option.getD_some]

theorem decode_surjective : Function.Surjective decode := by
  rintro ⟨n, A⟩
  exact ⟨(n, flatten A), by simp [decode, rectangle_flatten]⟩

theorem valid_iff_sse (A B : Square) : (∃ w, ValidWord A B w) ↔ SSE A B := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing A with
    | nil =>
      change A = B at hw
      subst A
      exact Relation.ReflTransGen.refl
    | cons t w ih =>
      rcases t with ⟨n, xs, ys⟩
      rw [ValidWord] at hw
      exact Relation.ReflTransGen.head
        (show Elementary A ⟨n, rectangle n A.1 ys * rectangle A.1 n xs⟩ from
          ⟨rectangle A.1 n xs, rectangle n A.1 ys, hw.1, rfl⟩)
        (ih _ hw.2)
  · intro h
    unfold SSE at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | @head a c step _ ih =>
      obtain ⟨R, S, e₁, e₂⟩ := step
      obtain ⟨w, hw⟩ := ih
      refine ⟨(c.1, flatten R, flatten S) :: w, ?_⟩
      rw [ValidWord, rectangle_flatten, rectangle_flatten]
      exact ⟨e₁, by rw [← e₂]; exact hw⟩

/-- A canonical representation with a fixed number of rows and columns. -/
abbrev Packed := ℕ × List (List ℕ)

def table (n : ℕ) (f : ℕ → ℕ → ℕ) : Packed :=
  (n, (List.range n).map fun i => (List.range n).map (f i))

def pack (A : Square) : Packed :=
  table A.1 fun i j =>
    if hi : i < A.1 then
      if hj : j < A.1 then A.2 ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0

theorem table_spec {n : ℕ} {f : ℕ → ℕ → ℕ} {M : Matrix (Fin n) (Fin n) ℕ}
    (h : ∀ i j, f i.val j.val = M i j) : table n f = pack ⟨n, M⟩ := by
  simp only [pack, table, Prod.mk.injEq, true_and, List.map_inj_left, List.mem_range]
  intro i hi j hj
  simpa only [dif_pos hi, dif_pos hj] using h ⟨i,hi⟩ ⟨j,hj⟩

theorem pack_injective : Function.Injective pack := by
  rintro ⟨m, M⟩ ⟨n, N⟩ h
  have hmn : m = n := congrArg Prod.fst h
  subst n
  simp only [pack, table, Prod.mk.injEq, true_and, List.map_inj_left, List.mem_range] at h
  suffices M = N by rw [this]
  ext i j
  simpa only [dif_pos i.isLt, dif_pos j.isLt] using h i i.isLt j j.isLt

def entry (n : ℕ) (xs : List ℕ) (i j : ℕ) : ℕ :=
  xs.getD (i * n + j) 0

def prodTable (m n : ℕ) (x y : List ℕ) : Packed :=
  table m fun i j =>
    ∑ k ∈ Finset.range n, entry n x i k * entry m y k j

theorem prod_spec (m n : ℕ) (x y : List ℕ) :
    prodTable m n x y = pack ⟨m, rectangle m n x * rectangle n m y⟩ := by
  apply table_spec
  intro i j
  rw [Matrix.mul_apply]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => entry n x i.val k * entry m y k j.val) n).symm

section PrimitiveRecursive

open Primrec

variable {α : Type} [Primcodable α]

theorem sum_prim {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => ∑ k ∈ Finset.range (n a), f a k) := by
  refine (Primrec.nat_rec' (h := fun a p => p.2 + f a p.1) hn (Primrec.const 0)
    (nat_add.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂).of_eq ?_
  intro a
  induction n a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih]

theorem table_prim {n : α → ℕ} {f : α → ℕ → ℕ → ℕ} (hn : Primrec n)
    (hf : Primrec (fun t : (α × ℕ) × ℕ => f t.1.1 t.1.2 t.2)) :
    Primrec (fun a => table (n a) (f a)) := by
  have hrows : Primrec (fun p : α × ℕ => (List.range (n p.1)).map (f p.1 p.2)) :=
    list_map (g := fun p j => f p.1 p.2 j) (list_range.comp (hn.comp fst)) hf.to₂
  exact Primrec.pair hn (list_map (list_range.comp hn) hrows.to₂)

theorem entry_prim {n i j : α → ℕ} {x : α → List ℕ}
    (hn : Primrec n) (hx : Primrec x) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => entry (n a) (x a) (i a) (j a) :=
  (list_getD 0).comp hx (nat_add.comp (nat_mul.comp hi hn) hj)

theorem pack_code_prim : Primrec (fun c : Code => pack (decode c)) := by
  refine (table_prim (n := Prod.fst) (f := fun c : Code => entry c.1 c.2)
    fst (entry_prim (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
      (snd.comp fst) snd)).of_eq ?_
  intro c
  exact table_spec (fun _ _ => rfl)

theorem prod_prim {m n : α → ℕ} {x y : α → List ℕ}
    (hm : Primrec m) (hn : Primrec n) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => prodTable (m a) (n a) (x a) (y a) := by
  unfold prodTable
  apply table_prim hm
  let q (z : ((α × ℕ) × ℕ) × ℕ) := z.1.1.1
  have hq : Primrec q := fst.comp (fst.comp fst)
  apply sum_prim (hn.comp (fst.comp fst))
  exact (nat_mul.comp
    (entry_prim (hn.comp hq) (hx.comp hq) (snd.comp (fst.comp fst)) snd)
    (entry_prim (hm.comp hq) (hy.comp hq) snd (snd.comp fst))).to₂

end PrimitiveRecursive

abbrev Factor := ℕ × List ℕ × List ℕ
abbrev Input := Code × Code

def advance (t : Factor) (a : Packed) : Option Packed :=
  if a = prodTable a.1 t.1 t.2.1 t.2.2 then
    some (prodTable t.1 a.1 t.2.2 t.2.1)
  else none

def step (s : Option Packed) (t : Factor) := s.bind (advance t)

theorem fail_stays (w : Word) : w.foldl step none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem run_spec (A B : Square) (w : Word) :
    w.foldl step (some (pack A)) = some (pack B) ↔ ValidWord A B w := by
  induction w generalizing A with
  | nil => simp [ValidWord, pack_injective.eq_iff]
  | cons t w ih =>
    obtain ⟨n, x, y⟩ := t
    obtain ⟨m, M⟩ := A
    change w.foldl step (advance (n,x,y) (pack ⟨m,M⟩)) = some (pack B) ↔ _
    have hm : (pack ⟨m,M⟩).1 = m := rfl
    simp only [advance, hm, prod_spec, pack_injective.eq_iff, Sigma.mk.injEq, heq_eq_eq,
      true_and, ValidWord]
    split
    · rename_i h
      rw [ih, and_iff_right h]
    · rename_i h
      simp [h, fail_stays]

def accepts (p : Input) (w : Word) : Bool :=
  decide (w.foldl step (some (pack (decode p.1))) = some (pack (decode p.2)))

theorem accepts_iff (p : Input) (w : Word) :
    accepts p w = true ↔ ValidWord (decode p.1) (decode p.2) w := by
  rw [accepts, decide_eq_true_eq, run_spec]

section

open Primrec

theorem advance_prim : Primrec₂ advance := by
  have hm : Primrec (fun z : Factor × Packed => z.2.1) := fst.comp snd
  have hn : Primrec (fun z : Factor × Packed => z.1.1) := fst.comp fst
  have hx : Primrec (fun z : Factor × Packed => z.1.2.1) := fst.comp (snd.comp fst)
  have hy : Primrec (fun z : Factor × Packed => z.1.2.2) := snd.comp (snd.comp fst)
  exact (Primrec.ite (Primrec.eq.comp snd (prod_prim hm hn hx hy))
    (option_some.comp (prod_prim hn hm hy hx)) (Primrec.const none)).to₂

theorem step_prim : Primrec₂ step :=
  (Primrec.option_bind (f := @Prod.fst (Option Packed) Factor) (g := fun z => advance z.2)
    fst (advance_prim.comp (snd.comp fst) snd).to₂).to₂

theorem accepts_prim : Primrec₂ accepts := by
  have hr : Primrec (fun z : Input × Word =>
      z.2.foldl step (some (pack (decode z.1.1)))) :=
    Primrec.list_foldl (h := fun _ s => step s.1 s.2) snd
      (option_some.comp (pack_code_prim.comp (fst.comp fst)))
      (step_prim.comp (fst.comp snd) (snd.comp snd)).to₂
  exact (Primrec.eq.comp hr (option_some.comp (pack_code_prim.comp (snd.comp fst)))).decide.to₂

end

open OpenProblems

/-- The positive-size convention of QED-E206 adds one to the size field. -/
def liftPos (a : QEDE206.SqMat) : Square := ⟨a.1 + 1, a.2⟩

/-- Collapse size zero to the one-by-one zero matrix. -/
def project : Square → QEDE206.SqMat
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨n+1, A⟩ => ⟨n, A⟩

private theorem zero_step (m n : ℕ) :
    QEDE206.Elem ⟨m, 0⟩ ⟨n, 0⟩ :=
  ⟨0, 0, (Matrix.zero_mul _).symm, (Matrix.zero_mul _).symm⟩

theorem project_step {a b : Square} (h : Elementary a b) :
    QEDE206.Elem (project a) (project b) := by
  obtain ⟨m, A⟩ := a
  obtain ⟨n, B⟩ := b
  obtain ⟨R, S, h₁, h₂⟩ := h
  cases m <;> cases n
  · exact zero_step 0 0
  · have hb : B = 0 := by
      rw [show B = S * R from h₂]
      ext i j
      simp [Matrix.mul_apply]
    subst B
    exact zero_step 0 _
  · have ha : A = 0 := by
      rw [show A = R * S from h₁]
      ext i j
      simp [Matrix.mul_apply]
    subst A
    exact zero_step _ 0
  · exact ⟨R, S, h₁, h₂⟩

theorem link (a : Square) : Elementary a (liftPos (project a)) := by
  obtain ⟨m, A⟩ := a
  cases m with
  | zero =>
    refine ⟨0, 0, ?_, (Matrix.zero_mul _).symm⟩
    ext i
    exact Fin.elim0 i
  | succ n =>
    exact ⟨A, (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℕ), (Matrix.mul_one A).symm,
      (Matrix.one_mul A).symm⟩

theorem swap {a b : Square} (h : Elementary a b) : Elementary b a := by
  obtain ⟨R, S, h₁, h₂⟩ := h
  exact ⟨S, R, h₂, h₁⟩

theorem lift_chain {a b : QEDE206.SqMat} (h : QEDE206.SSE a b) :
    SSE (liftPos a) (liftPos b) := by
  unfold QEDE206.SSE at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih =>
    apply Relation.ReflTransGen.tail ih
    rcases step with (h | h)
    · exact h
    · exact swap h

theorem project_iff (a b : Square) : QEDE206.SSE (project a) (project b) ↔ SSE a b := by
  constructor
  · intro h
    exact Relation.ReflTransGen.head (link a) ((lift_chain h).tail (swap (link b)))
  · intro h
    unfold SSE at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact Relation.ReflTransGen.tail ih (.inl (project_step step))

def raiseCode (c : Code) : Code := (c.1 + 1, c.2)

def lowerCode (c : Code) : Code := Nat.casesOn c.1 (0, []) (fun k => (k, c.2))

theorem lower_correct (c : Code) : QEDE206.decode (lowerCode c) = project (decode c) := by
  rcases c with ⟨_ | k, l⟩
  · simp [lowerCode, QEDE206.decode, project, decode]
    rfl
  · rfl

theorem raise_prim : Primrec raiseCode :=
  Primrec.pair (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem lower_prim : Primrec lowerCode :=
  Primrec.nat_casesOn Primrec.fst (Primrec.const (0, []))
    (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂

abbrev Decision := ComputablePred (fun p : Code × Code => SSE (decode p.1) (decode p.2))

theorem decision_iff_qed : Decision ↔ QEDE206.Claim := by
  unfold Decision QEDE206.Claim
  rw [ComputablePred.computable_iff, ComputablePred.computable_iff]
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨_, hf.comp (Primrec.pair (raise_prim.comp .fst) (raise_prim.comp .snd)).to_comp, ?_⟩
    funext p
    have e := congrFun he (raiseCode p.1, raiseCode p.2)
    exact (propext (project_iff (decode (raiseCode p.1)) (decode (raiseCode p.2)))).trans e
  · rintro ⟨f, hf, he⟩
    refine ⟨_, hf.comp (Primrec.pair (lower_prim.comp .fst) (lower_prim.comp .snd)).to_comp, ?_⟩
    funext p
    have e := congrFun he (lowerCode p.1, lowerCode p.2)
    simp only [lower_correct, project_iff] at e
    exact e

/-- The exact type of the new goal, with no theorem placeholder imported. -/
def Target : Prop :=
  ∃ solve : Code × Code → Option Word, Computable solve ∧
    ∀ p : Code × Code,
      ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
      ∀ w : Word, solve p = some w → ValidWord (decode p.1) (decode p.2) w

theorem target_implies_decision (h : Target) : Decision := by
  obtain ⟨solve, hc, hs⟩ := h
  refine ComputablePred.computable_iff.mpr ⟨_, Primrec.option_isSome.to_comp.comp hc, ?_⟩
  exact funext fun p => propext (hs p).1.symm

theorem target_implies_qed (h : Target) : QEDE206.Claim :=
  decision_iff_qed.mp (target_implies_decision h)

def candidate (n : ℕ) : Word := (Encodable.decode (α := Word) n).getD []

theorem candidate_prim : Primrec candidate :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

theorem candidate_encode (w : Word) : candidate (Encodable.encode w) = w := by
  simp [candidate]

/-- A negative decision admits every index. A positive one requires a valid witness. -/
def ready (b : Input → Bool) (p : Input) (n : ℕ) : Bool :=
  cond (b p) (accepts p (candidate n)) true

theorem ready_computable {b : Input → Bool} (hb : Computable b) :
    ComputablePred (fun z : Input × ℕ => ready b z.1 z.2 = true) := by
  refine ComputablePred.computable_iff.mpr ⟨fun z => ready b z.1 z.2, ?_, rfl⟩
  exact Computable.cond (hb.comp Computable.fst)
    (accepts_prim.comp Primrec.fst (candidate_prim.comp Primrec.snd)).to_comp
    (Computable.const true)

theorem decision_implies_target (h : Decision) : Target := by
  obtain ⟨b, hb, e⟩ := ComputablePred.computable_iff.mp h
  have spec (p : Input) : b p = true ↔ SSE (decode p.1) (decode p.2) :=
    Iff.of_eq (congrFun e p).symm
  have ex (p : Input) : ∃ n, ready b p n = true := by
    cases hbp : b p with
    | false => exact ⟨0, by simp [ready, hbp]⟩
    | true =>
      obtain ⟨w, hw⟩ := (valid_iff_sse _ _).mpr ((spec p).mp hbp)
      exact ⟨Encodable.encode w, by simp [ready, hbp, candidate_encode, accepts_iff, hw]⟩
  let pick (p : Input) := candidate (Nat.find (ex p))
  have hpick : Computable pick :=
    candidate_prim.to_comp.comp (Computable.find (P := fun p n => ready b p n = true)
      (ready_computable hb) ex)
  refine ⟨fun p => cond (b p) (some (pick p)) none,
    Computable.cond hb (Computable.option_some.comp hpick) (Computable.const none), ?_⟩
  intro p
  constructor
  · change (cond (b p) (some (pick p)) none).isSome = true ↔ _
    rw [← spec]
    cases b p <;> simp
  · intro w hw
    cases hbp : b p with
    | false => simp [hbp] at hw
    | true =>
      have hval := Nat.find_spec (ex p)
      simp only [ready, hbp, cond_true, accepts_iff] at hval
      simp only [hbp, cond_true, Option.some.injEq] at hw
      subst w
      exact hval

/-- Equivalence to the existing public statement, proved using its definitions alone. -/
theorem target_iff_qed : Target ↔ OpenProblems.QEDE206.Claim :=
  (show Target ↔ Decision from ⟨target_implies_decision, decision_implies_target⟩).trans
    decision_iff_qed

end WilliamsSSE.Checks

open WilliamsSSE

theorem solution :
    ∃ solve : Code × Code → Option Word, Computable solve ∧
      ∀ p : Code × Code,
        ((solve p).isSome = true ↔ SSE (decode p.1) (decode p.2)) ∧
        ∀ w : Word, solve p = some w → ValidWord (decode p.1) (decode p.2) w :=
  Checks.target_iff_qed.mpr OpenProblems.QEDE206.claim
