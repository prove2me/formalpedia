-- Prove2me | solution 1 for PIRLB.spir_randomness
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:09:41.42518+00:00
-- url     : https://prove2.me/submissions/b0fd0fb3-f655-4ad0-835c-5eabe4b75b56

import Definitions.hex_f3.hex_64.Def_PIRLB

open PIRLB
namespace PIRLB.Spiral

noncomputable section
def post {X Y α β : Type} (f : α → β) : OComp X Y α → OComp X Y β
  | .ret a => .ret (f a)
  | .query x k => .query x (fun y => post f (k y))

@[simp] theorem post_eval {X Y α β : Type} (O : X → Y) (f : α → β) (c : OComp X Y α) :
    (post f c).eval O = f (c.eval O) := by induction c <;> simp_all [post, OComp.eval]

@[simp] theorem post_queries {X Y α β : Type} (O : X → Y) (f : α → β) (c : OComp X Y α) :
    (post f c).queries O = c.queries O := by induction c <;> simp_all [post, OComp.queries]

def collect {X Y : Type} : List X → OComp X Y (List Y)
  | [] => .ret []
  | x :: xs => .query x (fun y => post (List.cons y) (collect xs))

@[simp] theorem collect_eval {X Y : Type} (O : X → Y) (xs : List X) :
    (collect xs).eval O = xs.map O := by induction xs <;> simp_all [collect, OComp.eval]

@[simp] theorem collect_queries {X Y : Type} (O : X → Y) (xs : List X) :
    (collect xs).queries O = xs := by induction xs <;> simp_all [collect,OComp.queries]

theorem fingerprint {X Y Ω : Type} [Fintype Ω] [Nonempty Ω] (O : Ω → X → Y) :
    ∃ (q : ℕ) (identify : OComp X Y (X → Y)), identify.QueryBounded q ∧
        ∀ ω, identify.eval (O ω) = O ω := by
  classical
  let I := {p : Ω × Ω // O p.1 ≠ O p.2}
  have hex (p : I) : ∃ x, O p.1.1 x ≠ O p.1.2 x := by
    by_contra! hf
    exact p.2 (funext hf)
  let coord (p : I) := Classical.choose (hex p)
  let xs := Finset.univ.toList.map coord
  have hinj (i j : Ω) (h : xs.map (O i) = xs.map (O j)) : O i = O j := by
    by_contra hg
    let p : I := ⟨(i,j),hg⟩
    have hm : coord p ∈ xs := List.mem_map.mpr ⟨p,by simp,rfl⟩
    exact (Classical.choose_spec (hex p)) (List.map_eq_map_iff.mp h _ hm)
  let lookup (a : List Y) : X → Y := if h : ∃ ω, xs.map (O ω) = a then O h.choose else O (Classical.ofNonempty)
  refine ⟨xs.length, post lookup (collect xs), ?_, ?_⟩
  · intro O'; simp
  · intro ω
    simp only [post_eval,collect_eval,lookup]
    rw [dif_pos (show ∃ i, xs.map (O i) = xs.map (O ω) from ⟨ω,rfl⟩)]
    exact hinj _ _ (Classical.choose_spec (show ∃ i, xs.map (O i) = xs.map (O ω) from ⟨ω,rfl⟩))

end
end PIRLB.Spiral

open Finset
namespace PIRLB.Spiral
private theorem prob_uniform_pair {A B : Type*} [Fintype A] [Fintype B]
    (event : A × B → Prop) :
    prob event = (∑ a, prob fun b => event (a,b)) / Fintype.card A := by
  classical
  simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]

private theorem prob_false_eq_compl {B : Type*} [Fintype B] [Nonempty B]
    (f : B → Bool) :
    prob (fun b => f b = false) = 1 - prob (fun b => f b = true) := by
  classical
  have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let a := fun b : B => if f b = true then (1:ℝ) else 0
  have he : prob (fun b => f b = false) = (∑ b, (1-a b)) / Fintype.card B := by
    unfold prob
    rw [← Finset.sum_boole (R := ℝ)]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : f b = false <;> simp [a,hb, Bool.eq_true_of_not_eq_false, Bool.eq_false_of_not_eq_true]
  calc
    _ = (∑ b, (1-a b)) / Fintype.card B := he
    _ = 1 - (∑ b, a b) / Fintype.card B := by
      simp [Finset.sum_sub_distrib, sub_div, hc]
    _ = _ := by
      simp [prob,a, Finset.sum_boole]
      congr 1
      ext b
      simp

theorem prob_uniform_challenge {B : Type*} [Fintype B] [Nonempty B]
    (f₀ f₁ : B → Bool) :
    prob (fun x : Bool × B => (if x.1 then f₁ x.2 else f₀ x.2) = x.1) =
      (1 + prob (fun b => f₁ b = true) - prob (fun b => f₀ b = true)) / 2 := by
  rw [prob_uniform_pair, Fintype.sum_bool]
  change (prob (fun b => f₁ b = true) + prob (fun b => f₀ b = false)) / (Fintype.card Bool : ℝ) = _
  rw [Fintype.card_bool]
  push_cast
  rw [prob_false_eq_compl]
  ring


noncomputable section
variable {n k s : ℕ} (P : SPIR n k s)

/-- A test of the offline messages, online messages and actual oracle. -/
def marginal (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d : DB n) (q : Batch n k) : ℝ :=
  prob fun ω : P.Coins =>
    let x := P.run d q ω
    test (P.oracle ω.1) (P.offline d ω).2 (x.cmsgs,x.smsgs)

theorem marginal_query_le (hp : ∀ r, P.Private 0 r)
    (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d : DB n) (q₀ q₁ : Batch n k) : marginal P test d q₁ ≤ marginal P test d q₀ := by
  classical
  obtain ⟨r,c,hbound,he⟩ := fingerprint P.oracle
  let A := fun (_ : P.ΩR) (f : Bits) (τ : List Bits × List Bits) =>
    post (fun O => decide (test O f τ)) c
  have hb : ∀ R f τ, (A R f τ).QueryBounded r := by
    intro R f τ O; simpa [A] using hbound O
  let F := fun q (ω : P.Coins) =>
    let x := P.run d q ω
    decide (test (P.oracle ω.1) (P.offline d ω).2 (x.cmsgs,x.smsgs))
  have h : prob (fun x : Bool × P.Coins =>
      (if x.1 then F q₁ x.2 else F q₀ x.2) = x.1) ≤ 1/2 + 0 := by
    convert hp r d q₀ q₁ A hb using 1
    congr 1; funext ⟨b,ω⟩; cases b <;> simp [F,A,he]
  rw [prob_uniform_challenge] at h
  simpa [marginal,F] using (show prob (fun ω => F q₁ ω = true) ≤ prob (fun ω => F q₀ ω = true) by linarith)

theorem marginal_database_le (hd : ∀ r, P.DataPrivate 0 r)
    (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d₀ d₁ : DB n) (q : Batch n k) (hread : read d₀ q = read d₁ q) :
    marginal P test d₁ q ≤ marginal P test d₀ q := by
  classical
  obtain ⟨r,c,hbound,he⟩ := fingerprint P.oracle
  let A := fun (_ : Fin (2^s)) (f : Bits) (τ : List Bits × List Bits) =>
    post (fun O => decide (test O f τ)) c
  have hb : ∀ st f τ, (A st f τ).QueryBounded r := by
    intro st f τ O; simpa [A] using hbound O
  let F := fun d (ω : P.Coins) =>
    let x := P.run d q ω
    decide (test (P.oracle ω.1) (P.offline d ω).2 (x.cmsgs,x.smsgs))
  have h : prob (fun x : Bool × P.Coins =>
      (if x.1 then F d₁ x.2 else F d₀ x.2) = x.1) ≤ 1/2 + 0 := by
    convert hd r q d₀ d₁ hread A hb using 1
    congr 1; funext ⟨b,ω⟩; cases b <;> simp [F,A,he]
  rw [prob_uniform_challenge] at h
  simpa [marginal,F] using (show prob (fun ω => F d₁ ω = true) ≤ prob (fun ω => F d₀ ω = true) by linarith)

/-- At least two coordinates suffice because a uniform batch may be replaced by a
constant batch for either coordinate. The distribution of the observable
transcript and oracle has no dependence on the input database or the batch. -/
theorem marginal_eq (hn : 2 ≤ n) (hp : ∀ r, P.Private 0 r) (hd : ∀ r, P.DataPrivate 0 r)
    (test : (P.X → P.Y) → Bits → (List Bits × List Bits) → Prop)
    (d d' : DB n) (q q' : Batch n k) :
    marginal P test d q = marginal P test d' q' := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have compare (d d' : DB n) (q q' : Batch n k) :
      marginal P test d q ≤ marginal P test d' q' := by
    let mid := fun x => if x=i then d i else d' x
    calc
      marginal P test d q ≤ marginal P test d (fun _ => i) := marginal_query_le P hp _ _ _ _
      _ ≤ marginal P test mid (fun _ => i) :=
        marginal_database_le P hd _ _ _ _ (by funext b; simp [read,mid])
      _ ≤ marginal P test mid (fun _ => j) := marginal_query_le P hp _ _ _ _
      _ ≤ marginal P test d' (fun _ => j) :=
        marginal_database_le P hd _ _ _ _ (by funext b; simp [read,mid,hji])
      _ ≤ marginal P test d' q' := marginal_query_le P hp _ _ _ _
  exact le_antisymm (compare d d' q q') (compare d' d q' q)

end
end PIRLB.Spiral

open Finset
namespace PIRLB.Spiral

noncomputable section
variable {n k s : ℕ} (P : SPIR n k s)

def offlineMass (test : (P.X → P.Y) → Fin (2^s) → Bits → Prop)
    (d : DB n) : ℝ :=
  prob fun ω : P.Coins => test (P.oracle ω.1) (P.offline d ω).1 (P.offline d ω).2

theorem offline_database_le (hd : ∀ r, P.DataPrivate 0 r)
    (test : (P.X → P.Y) → Fin (2^s) → Bits → Prop)
    (d₀ d₁ : DB n) (q : Batch n k) (hread : read d₀ q = read d₁ q) :
    offlineMass P test d₁ ≤ offlineMass P test d₀ := by
  classical
  obtain ⟨r,c,hbound,he⟩ := fingerprint P.oracle
  let A := fun (st : Fin (2^s)) (f : Bits) (_ : List Bits × List Bits) =>
    post (fun O => decide (test O st f)) c
  have hb : ∀ st f τ, (A st f τ).QueryBounded r := by
    intro st f τ O; simpa [A] using hbound O
  let F := fun d (ω : P.Coins) =>
    decide (test (P.oracle ω.1) (P.offline d ω).1 (P.offline d ω).2)
  have h : prob (fun x : Bool × P.Coins =>
      (if x.1 then F d₁ x.2 else F d₀ x.2) = x.1) ≤ 1/2 + 0 := by
    convert hd r q d₀ d₁ hread A hb using 1
    congr 1; funext ⟨b,ω⟩; cases b <;> simp [F,A,he]
  rw [prob_uniform_challenge] at h
  simpa [offlineMass,F] using (show prob (fun ω => F d₁ ω = true) ≤ prob (fun ω => F d₀ ω = true) by linarith)

/-- The law of the entire offline client-side view, jointly with the actual oracle,
is database-independent. Only data privacy is used. -/
theorem offline_eq (hn : 2 ≤ n) (hd : ∀ r, P.DataPrivate 0 r)
    (test : (P.X → P.Y) → Fin (2^s) → Bits → Prop)
    (d d' : DB n) :
    prob (fun ω : P.Coins => test (P.oracle ω.1) (P.offline d ω).1 (P.offline d ω).2) =
      prob (fun ω : P.Coins => test (P.oracle ω.1) (P.offline d' ω).1 (P.offline d' ω).2) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hji : j ≠ i := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  have compare (d d' : DB n) : offlineMass P test d ≤ offlineMass P test d' := by
    let mid : DB n := fun x => if x=i then d i else d' x
    calc
      offlineMass P test d ≤ offlineMass P test mid := offline_database_le P hd test mid d
        (fun _ => i) (by funext j; simp [read,mid])
      _ ≤ offlineMass P test d' := offline_database_le P hd test d' mid
        (fun _ => j) (by funext t; simp [read,mid,hji])
  exact le_antisymm (compare d d') (compare d' d)

private theorem cast_card_pair {A B : Type*} [Fintype A] [Fintype B] (F : A × B → Prop) :
    prob F = (∑ a, prob fun b => F (a,b)) / Fintype.card A := by
  classical
  simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
    ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm]

private theorem coin_drop {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (F : A → Prop) : prob (fun z : A × B => F z.1) = prob F := by
  classical
  have hc : (Fintype.card B : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cast_card_pair]
  unfold prob
  rw [← Finset.sum_boole (R := ℝ) F]
  congr 1
  apply sum_congr rfl
  intro a _
  by_cases h : F a <;> simp [h,hc]

private theorem conditioned_law {Ω C Y : Type*} [Fintype Ω] [Fintype C] [Nonempty Ω]
    (O : Ω → Y) (seed : Ω) (f₀ f₁ : Ω → C → Prop)
    (ha : ∀ u, O u = O seed → ∀ c, f₀ u c ↔ f₀ seed c)
    (hb : ∀ u, O u = O seed → ∀ c, f₁ u c ↔ f₁ seed c)
    (heq : prob (fun z : Ω × C => O z.1 = O seed ∧ f₀ z.1 z.2) =
           prob (fun z : Ω × C => O z.1 = O seed ∧ f₁ z.1 z.2)) :
    prob (f₀ seed) = prob (f₁ seed) := by
  classical
  let h := prob fun u => O u=O seed
  have pos : 0 < h := by
    unfold h prob
    apply div_pos
    · exact_mod_cast Finset.card_pos.mpr ⟨seed, by simp⟩
    · positivity
  have fiber (f : Ω → C → Prop) (hu : ∀ u, O u=O seed → ∀ c, f u c ↔ f seed c) :
      prob (fun z : Ω × C => O z.1=O seed ∧ f z.1 z.2) = h * prob (f seed) := by
    rw [cast_card_pair]
    have b (u : Ω) : prob (fun c => O u=O seed ∧ f u c) =
        if O u=O seed then prob (f seed) else 0 := by
      by_cases h' : O u=O seed
      · simp only [h', true_and, ite_true, hu u h']
      · simp [h',prob]
    simp_rw [b]
    unfold h prob
    rw [← Finset.sum_boole (R := ℝ) (fun u => O u=O seed), div_mul_eq_mul_div, Finset.sum_mul]
    congr 1
    apply sum_congr rfl
    intro u _
    by_cases h' : O u=O seed <;> simp [h']
  rw [fiber f₀ ha, fiber f₁ hb] at heq
  exact mul_left_cancel₀ pos.ne' heq

/-- Isolate a particular oracle in the support and erase irrelevant online coins. -/
theorem offline_fixed_oracle (hn : 2 ≤ n) (hd : ∀ r, P.DataPrivate 0 r)
    (seed : P.ΩO) (test : Fin (2^s) → Bits → Prop) (d d' : DB n) :
    prob (fun z : P.ΩR × P.ΩF => let st := P.setup (P.oracle seed) d z.1 z.2; test st.1 st.2) =
    prob (fun z : P.ΩR × P.ΩF => let st := P.setup (P.oracle seed) d' z.1 z.2; test st.1 st.2) := by
  let f (d : DB n) (u : P.ΩO) (z : P.ΩR × P.ΩF × P.ΩC × P.ΩV) :=
    let st := P.setup (P.oracle u) d z.1 z.2.1
    test st.1 st.2
  let g (d : DB n) (r : P.ΩR) (a : P.ΩF) :=
    let st := P.setup (P.oracle seed) d r a
    test st.1 st.2
  have hf (d : DB n) (u : P.ΩO) (he : P.oracle u=P.oracle seed)
      (z : P.ΩR × P.ΩF × P.ΩC × P.ΩV) : f d u z ↔ f d seed z := by simp [f,he]
  have h := conditioned_law P.oracle seed (f d) (f d') (hf d) (hf d')
    (offline_eq P hn hd (fun O s t => O=P.oracle seed ∧ test s t) d d')
  have changebase (d : DB n) : prob (f d seed) = prob (fun z : P.ΩR × P.ΩF => g d z.1 z.2) := by
    change prob (fun z : P.ΩR × P.ΩF × P.ΩC × P.ΩV => g d z.1 z.2.1) =
      prob (fun z : P.ΩR × P.ΩF => g d z.1 z.2)
    rw [cast_card_pair, cast_card_pair (fun z : P.ΩR × P.ΩF => g d z.1 z.2)]
    congr 1
    apply sum_congr rfl
    intro r _
    exact coin_drop (A := P.ΩF) (B := P.ΩC × P.ΩV) (g d r)
  rw [changebase,changebase] at h
  exact h

theorem online_fixed_oracle (hn : 2 ≤ n) (hp : ∀ r, P.Private 0 r)
    (hd : ∀ r, P.DataPrivate 0 r) (seed : P.ΩO)
    (test : Bits → (List Bits × List Bits) → Prop) (d d' : DB n) (Q Q' : Batch n k) :
    prob (fun z : P.ΩR × P.ΩF × P.ΩC × P.ΩV =>
      let ω := (seed,z)
      let x := P.run d Q ω
      test (P.offline d ω).2 (x.cmsgs,x.smsgs)) =
    prob (fun z : P.ΩR × P.ΩF × P.ΩC × P.ΩV =>
      let ω := (seed,z)
      let x := P.run d' Q' ω
      test (P.offline d' ω).2 (x.cmsgs,x.smsgs)) := by
  let f (d : DB n) (Q : Batch n k) (u : P.ΩO) (z : P.ΩR × P.ΩF × P.ΩC × P.ΩV) :=
    let ω := (u,z)
    let x := P.run d Q ω
    test (P.offline d ω).2 (x.cmsgs,x.smsgs)
  have hf (d : DB n) (Q : Batch n k) (u : P.ΩO) (he : P.oracle u=P.oracle seed)
      (z : P.ΩR × P.ΩF × P.ΩC × P.ΩV) : f d Q u z ↔ f d Q seed z := by
    simp only [f, SPIR.run, SPIR.offline,he]
  exact conditioned_law P.oracle seed (f d Q) (f d' Q') (hf d Q) (hf d' Q')
    (marginal_eq P hn hp hd (fun O bits τ => O=P.oracle seed ∧ test bits τ) d d' Q Q')

end
end PIRLB.Spiral

namespace PIRLB.Spiral

variable {n k s : ℕ} (P : SPIR n k s) (O : P.X → P.Y) (Q : Batch n k)

private def prefixRun (cv : Fin (2 ^ s) × P.ΩC) (sv : DB n × P.ΩR × P.ΩV)
    (t : ℕ) : Scheme.Exec P.X P.Y :=
  (P.step O cv.1 Q cv.2 sv.1 sv.2.1 sv.2.2)^[t] ⟨[], [], []⟩

def splitExec (cv : Fin (2 ^ s) × P.ΩC) (sv : DB n × P.ΩR × P.ΩV) :
    Scheme.Exec P.X P.Y :=
  prefixRun P O Q cv sv P.rounds

def splitTrans (cv : Fin (2 ^ s) × P.ΩC) (sv : DB n × P.ΩR × P.ΩV) :
    List Bits × List Bits :=
  ((splitExec P O Q cv sv).cmsgs, (splitExec P O Q cv sv).smsgs)

private theorem prefixRun_succ (cv : Fin (2 ^ s) × P.ΩC)
    (sv : DB n × P.ΩR × P.ΩV) (t : ℕ) :
    prefixRun P O Q cv sv (t+1) =
      P.step O cv.1 Q cv.2 sv.1 sv.2.1 sv.2.2 (prefixRun P O Q cv sv t) :=
  Function.iterate_succ_apply' _ _ _

private theorem prefix_rect (cv cv' : Fin (2 ^ s) × P.ΩC)
    (sv sv' : DB n × P.ΩR × P.ΩV) (t : ℕ)
    (hc : (prefixRun P O Q cv sv t).cmsgs = (prefixRun P O Q cv' sv' t).cmsgs)
    (hs : (prefixRun P O Q cv sv t).smsgs = (prefixRun P O Q cv' sv' t).smsgs) :
    prefixRun P O Q cv sv' t = prefixRun P O Q cv' sv' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [prefixRun_succ, SPIR.step, List.append_singleton_inj] at hc hs
    rw [prefixRun_succ, prefixRun_succ, ih hc.1 hs.1]
    have hmsg := hc.2
    rw [hs.1] at hmsg
    simp only [SPIR.step,hmsg]

/-- The sender views in a fixed interactive transcript form a rectangle.
The induction retains the second server's complete, unobserved oracle history. -/
theorem splitTrans_rect {cv cv' : Fin (2 ^ s) × P.ΩC}
    {sv sv' : DB n × P.ΩR × P.ΩV} {τ : List Bits × List Bits}
    (h₁ : splitTrans P O Q cv sv = τ) (h₂ : splitTrans P O Q cv' sv' = τ) :
    splitTrans P O Q cv sv' = τ := by
  have he := h₁.trans h₂.symm
  have hx := prefix_rect P O Q cv cv' sv sv' P.rounds (congrArg Prod.fst he) (congrArg Prod.snd he)
  change splitExec P O Q cv sv' = splitExec P O Q cv' sv' at hx
  simpa only [splitTrans,hx] using h₂

end PIRLB.Spiral

namespace PIRLB.Spiral
open Finset

theorem prob_pair_right_congr {U C : Type*} [Fintype U] [Fintype C]
    (E F : U × C → Prop) (h : ∀ c, prob (fun u => E (u,c)) = prob (fun u => F (u,c))) :
    prob E = prob F := by
  classical
  have hmean (G : U × C → Prop) :
      prob G = (∑ c, prob fun u => G (u,c)) / Fintype.card C := by
    simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type,
      ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul]
    rw [Finset.sum_comm]
  rw [hmean, hmean, Finset.sum_congr rfl (fun c _ => h c)]

theorem prob_via_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (E : A → Prop) (F : B → Prop) (h : ∀ a, E a ↔ F (e a)) :
    prob E = prob F := by
  classical
  simp only [prob, ← Finset.sum_boole (R := ℝ), Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun a => by simp only [h a])

theorem prob_all {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop}
    (h : 1 ≤ prob E) (w : Ω) : E w := by
  classical
  have hn : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  unfold prob at h
  have hb := (le_div_iff₀ hn).mp h
  simp only [one_mul] at hb
  have heq : (Finset.univ.filter E).card = (Finset.univ : Finset Ω).card := by
    apply le_antisymm (Finset.card_le_card (Finset.filter_subset _ _))
    simpa only [Finset.card_univ] using (show Fintype.card Ω ≤ (Finset.univ.filter E).card by exact_mod_cast hb)
  have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset E Finset.univ) heq.ge
  exact (Finset.mem_filter.mp (hall.symm ▸ Finset.mem_univ w)).2

end PIRLB.Spiral

namespace PIRLB.Spiral
open Finset
noncomputable section

private def tally {A : Type*} [Fintype A] (f : A → Prop) : ℕ := by
  classical
  exact (univ.filter f).card

private theorem tally_sum {A : Type*} [Fintype A] (f : A → Prop) [DecidablePred f] :
    tally f = ∑ a, if f a then 1 else 0 := by
  classical
  rw [sum_boole]
  unfold tally
  congr 1
  ext a
  simp

private theorem tally_filter {A : Type*} [Fintype A] (f : A → Prop) [DecidablePred f] :
    tally f = (univ.filter f).card := by
  classical
  unfold tally
  congr 1
  ext a
  simp

private theorem tally_agree {A : Type*} [Fintype A] {f g : A → Prop}
    (h : ∀ a, f a ↔ g a) : tally f = tally g :=
  congrArg tally (funext fun a => propext (h a))

private theorem tally_prob_eq {A : Type*} [Fintype A] [Nonempty A] {f g : A → Prop}
    (h : prob f = prob g) : tally f = tally g := by
  change (tally f : ℝ) / (Fintype.card A) = (tally g : ℝ) / Fintype.card A at h
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact_mod_cast (div_left_inj' hc).mp h

private theorem tally_parts {A B : Type*} [Fintype A] (key : A → B) (S : Finset B)
    (h : ∀ a, key a ∈ S) : (∑ b ∈ S, tally fun a => key a=b) = Fintype.card A := by
  classical
  simp_rw [tally_sum]
  rw [sum_comm]
  simp [h]

private theorem tally_tags {A K : Type*} [Fintype A] [Fintype K] (tag : A → K) (live : A → Prop) :
    (∑ x, tally fun a => live a ∧ tag a = x) = tally live := by
  classical
  simp_rw [tally_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : live a <;> simp [ha]

private theorem tally_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → B → Prop) :
    (∑ a, tally (f a)) = tally (fun ab : A × B => f ab.1 ab.2) := by
  classical
  simp_rw [tally_sum]
  exact (Fintype.sum_prod_type (fun ab : A × B => if f ab.1 ab.2 then (1:ℕ) else 0)).symm

private theorem tally_rect {A B : Type*} [Fintype A] [Fintype B] (f : A → Prop) (g : B → Prop) :
    tally f * tally g = tally (fun ab : A × B => f ab.1 ∧ g ab.2) := by
  classical
  rw [← tally_prod (fun a b => f a ∧ g b)]
  rw [tally_sum f, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  by_cases ha : f a
  · simp [ha]
  · simp [ha,tally]

private theorem rectangle_square {K : Type*} [Fintype K] (p : ℕ) (α β : K → ℕ)
    (h : ∀ x, p ≤ α x * β x) : Fintype.card K ^ 2 * p ≤ (∑ x, α x)*(∑ x, β x) := by
  have pair (x y : K) : 2*p ≤ α x*β y+α y*β x := by
    have hx : (p:ℝ) ≤ (α x:ℝ)*(β x:ℝ) := by exact_mod_cast h x
    have hy : (p:ℝ) ≤ (α y:ℝ)*(β y:ℝ) := by exact_mod_cast h y
    have hp := mul_le_mul hx hy (by positivity) (by positivity)
    have hs : (2*(p:ℝ))^2 ≤ ((α x:ℝ)*β y + (α y:ℝ)*β x)^2 := by
      nlinarith only [hp, sq_nonneg ((α x:ℝ)*β y - (α y:ℝ)*β x)]
    exact_mod_cast le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) hs
  have htwo : 2*(Fintype.card K ^ 2 * p) ≤ 2*((∑ x, α x)*(∑ x, β x)) := calc
    _ = ∑ _x : K, ∑ _y : K, 2*p := by simp; ring
    _ ≤ ∑ x, ∑ y, (α x*β y + α y*β x) :=
      sum_le_sum (fun x _ => sum_le_sum (fun y _ => pair x y))
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, ← sum_mul]; ring
  omega

/-- In a rectangular protocol with key-independent state and transcript marginals,
perfect reconstruction forces at least as many shared-coin values as keys. -/
theorem rectangle_key_bound
    {K A V R C B : Type*} [Fintype K] [Nonempty K] [Fintype A] [Nonempty A]
    [Fintype V] [Nonempty V] [Fintype R]
    (c : K → A → C) (share : A → R) (tr : C → K → R → V → B) (out : C → B → K)
    (hrect : ∀ (u u' : C) (x x' : K) (r r' : R) (v v' : V),
      tr u x r v = tr u' x' r' v' → tr u x' r' v' = tr u x r v)
    (hstate : ∀ x x' (test : C → Prop), prob (fun a => test (c x a)) = prob (fun a => test (c x' a)))
    (hpub : ∀ x x' b, prob (fun a : A × V => tr (c x a.1) x (share a.1) a.2 = b) =
      prob (fun a : A × V => tr (c x' a.1) x' (share a.1) a.2 = b))
    (hcorr : ∀ x a v, out (c x a) (tr (c x a) x (share a) v) = x) :
    Fintype.card K ≤ Fintype.card R := by
  classical
  let x₀ : K := Classical.choice inferInstance
  let live (u : C) (b : B) := ∃ x r v, tr u x r v = b
  let active (x : K) (r : R) (v : V) (b : B) := ∃ u, tr u x r v = b
  have product (u : C) (x : K) (r : R) (v : V) (b : B) :
      live u b ∧ active x r v b ↔ tr u x r v = b := by
    constructor
    · rintro ⟨⟨x',r',v',h⟩, ⟨u',h'⟩⟩
      exact (hrect u u' x' x r' r v' v (h.trans h'.symm)).trans h
    · exact fun h => ⟨⟨x,r,v,h⟩,⟨u,h⟩⟩
  let realTr (x : K) (av : A × V) := tr (c x av.1) x (share av.1) av.2
  let allTr (w : A × K × R × V) := tr (c x₀ w.1) w.2.1 w.2.2.1 w.2.2.2
  let labels := univ.image allTr
  let p (b : B) := tally (fun av => realTr x₀ av=b)
  let α (b : B) (x : K) := tally (fun a => live (c x₀ a) b ∧ out (c x₀ a) b = x)
  let β (b : B) (x : K) := tally (fun rv : R × V => active x rv.1 rv.2 b)
  have hcell (b : B) (x : K) : p b ≤ α b x * β b x := by
    let L := univ.filter (fun a : A => live (c x a) b ∧ out (c x a) b=x)
    let S := univ.filter (fun rv : R × V => active x rv.1 rv.2 b)
    let H := univ.filter (fun av : A × V => realTr x av=b)
    have hP : p b = H.card := tally_prob_eq (hpub x₀ x b)
    have hA : α b x = L.card := (tally_prob_eq
      (hstate x₀ x (fun u => live u b ∧ out u b=x))).trans (tally_filter _)
    have hB : β b x = S.card := rfl
    rw [hP,hA,hB, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun av : A × V => (av.1,share av.1,av.2))
    · intro av hav
      have ht := (mem_filter.mp hav).2
      have hopen := (product (c x av.1) x (share av.1) av.2 b).mpr ht
      apply mem_product.mpr
      exact ⟨mem_filter.mpr ⟨mem_univ _,hopen.1,by simpa [←ht,realTr] using hcorr x av.1 av.2⟩,
        mem_filter.mpr ⟨mem_univ _,hopen.2⟩⟩
    · intro av _ bv _ heq
      exact Prod.ext (congrArg (fun w : A × R × V => w.1) heq) (congrArg (fun w : A × R × V => w.2.2) heq)
  have hfactor (b : B) : (∑ x, α b x)*(∑ x, β b x) = tally (fun w => allTr w = b) := by
    have hL : (∑ x, α b x) = tally (fun a => live (c x₀ a) b) :=
      tally_tags (fun a => out (c x₀ a) b) _
    have hS : (∑ x, β b x) = tally (fun w : K × R × V => active w.1 w.2.1 w.2.2 b) :=
      tally_prod (fun x (rv : R × V) => active x rv.1 rv.2 b)
    rw [hL,hS,tally_rect]
    exact tally_agree fun w => product (c x₀ w.1) w.2.1 w.2.2.1 w.2.2.2 b
  have hp : (∑ b ∈ labels, p b) = Fintype.card (A × V) := tally_parts (realTr x₀) labels
    (fun av => mem_image.mpr ⟨(av.1,x₀,share av.1,av.2),mem_univ _,rfl⟩)
  have hall : (∑ b ∈ labels, tally (fun w => allTr w=b)) = Fintype.card (A × K × R × V) :=
    tally_parts _ labels (fun w => mem_image_of_mem _ (mem_univ w))
  have h := sum_le_sum (s := labels) (fun b _ =>
    (rectangle_square (p b) (α b) (β b) (hcell b)).trans_eq (hfactor b))
  rw [←mul_sum,hp,hall] at h
  simp only [Fintype.card_prod] at h
  by_contra! hn
  have hpos : 0 < Fintype.card K * Fintype.card A * Fintype.card V := by positivity
  have hh := Nat.mul_lt_mul_of_pos_right hn hpos
  nlinarith only [h,hh]

end
end PIRLB.Spiral

open PIRLB PIRLB.Spiral

theorem solution {n k s : ℕ} (hkn : k < n) (P : SPIR n k s)
    (hR : Fintype.card P.ΩR < 2 ^ k)
    (hcor : P.Correct 1) (hpriv : ∀ q, P.Private 0 q) (hdata : ∀ q, P.DataPrivate 0 q) :
    False := by
  classical
  have hn : 2 ≤ n := by
    by_contra! h
    have hk : k = 0 := by omega
    have hpos : 0 < Fintype.card P.ΩR := Fintype.card_pos
    simp only [hk,pow_zero] at hR
    omega
  let Q : Batch n k := Fin.castLE hkn.le
  let embed (y : Fin k → Bool) (j : Fin n) := if h : j.val < k then y ⟨j.val,h⟩ else false
  have hread (y : Fin k → Bool) : read (embed y) Q = y := by
    funext i
    simp [PIRLB.read,embed,Q]
  let seed : P.ΩO := Classical.ofNonempty
  let O := P.oracle seed
  let A := (P.ΩR × P.ΩF) × P.ΩC
  let client (x : Fin k → Bool) (a : A) : Fin (2^s) × P.ΩC :=
    ((P.setup O (embed x) a.1.1 a.1.2).1, a.2)
  let shared (a : A) := a.1.1
  let trans (u : Fin (2^s) × P.ΩC) (x : Fin k → Bool) (r : P.ΩR) (v : P.ΩV) :=
    splitTrans P O Q u (embed x, r, v)
  let output (u : Fin (2^s) × P.ΩC) (t : List Bits × List Bits) :=
    (P.output u.1 Q u.2 t.2).eval O
  let rebracket : A × P.ΩV ≃ P.ΩR × P.ΩF × P.ΩC × P.ΩV :=
    { toFun := fun w => (w.1.1.1,w.1.1.2,w.1.2,w.2)
      invFun := fun z => (((z.1,z.2.1),z.2.2.1),z.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let pub (x : Fin k → Bool) (t : List Bits × List Bits) (z : P.ΩR × P.ΩF × P.ΩC × P.ΩV) :=
    let e := P.run (embed x) Q (seed,z)
    (e.cmsgs,e.smsgs) = t
  have honest (x : Fin k → Bool) (t : List Bits × List Bits) :
      prob (fun w : A × P.ΩV => trans (client x w.1) x (shared w.1) w.2 = t) =
      prob (pub x t) :=
    prob_via_equiv rebracket _ _ (fun _ => Iff.rfl)
  have bound := rectangle_key_bound client shared trans output
    (fun _ _ _ _ _ _ _ _ h => splitTrans_rect P O Q rfl h.symm)
    (fun x x' test => prob_pair_right_congr _ _ (fun coin =>
      offline_fixed_oracle P hn hdata seed (fun st _ => test (st,coin)) (embed x) (embed x')))
    (fun x x' t => (honest x t).trans ((online_fixed_oracle P hn hpriv hdata seed
      (fun _ τ => τ = t) (embed x) (embed x') Q Q).trans (honest x' t).symm))
    (fun x a v => (prob_all (hcor (embed x) Q) (seed, a.1.1, a.1.2, a.2,v)).trans (hread x))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at bound
  omega
