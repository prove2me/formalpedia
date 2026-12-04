-- Prove2me | solution 1 for MinDegST.AddOne.lemma_16_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T00:23:25.146924+00:00
-- url     : https://prove2.me/submissions/89607268-8920-4b5f-b24d-a8ce88b61808

import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Definitions.hex_14.hex_aa.Def_MinDegST_AddOne_Molecules
import Definitions.hex_e6.hex_ab.Def_MinDegST_AddOne_PathEncoding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Algebra.Group.Action.Defs
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Definitions.hex_fe.hex_ac.Def_MinDegST_ChainProgram
import Theorems.hex_47.hex_61.Thm_MinDegST_Chains_sim_spec
import Definitions.hex_c6.hex_c7.Def_MinDegST_AddOne_Inputs
import Theorems.hex_ba.hex_f9.Thm_MinDegST_AddOne_lemma_14_3
import Theorems.hex_71.hex_4d.Thm_MinDegST_AddOne_lemma_14_6
import Theorems.hex_b6.hex_4a.Thm_MinDegST_AddOne_lemma_16_9
import Theorems.hex_52.hex_fa.Thm_MinDegST_Chains_main_spec
import Theorems.hex_94.hex_68.Thm_MinDegST_Chains_half_flow_augmenting_chains

set_option maxHeartbeats 2000000

section
set_option autoImplicit false

open Classical

namespace MinDegST.AddOne.Dev.L169

variable {n : ℕ}

def Conn (F : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∃ p : F.Walk u v, ∀ a ∈ p.support, a ∈ S

lemma mem_pathVerts {F : SimpleGraph (Fin n)} {x y v : Fin n} :
    v ∈ pathVerts F x y ↔ ∃ p : F.Walk x y, p.IsPath ∧ v ∈ p.support := by
  simp [pathVerts]

lemma path_sub_walk {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {u v : Fin n}
    {p q : F.Walk u v} (hp : p.IsPath) : ∀ a ∈ p.support, a ∈ q.support := by
  classical
  intro a ha
  have h : (⟨p, hp⟩ : F.Path u v) = q.toPath := hF.path_unique _ _
  have h' : p = (q.toPath : F.Walk u v) := congrArg Subtype.val h
  rw [h'] at ha
  exact SimpleGraph.Walk.support_toPath_subset q ha

lemma pathVerts_sub_conn {F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {S : Finset (Fin n)}
    (hS : Conn F S) {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) : pathVerts F u v ⊆ S := by
  intro a ha
  obtain ⟨p, hp, hap⟩ := mem_pathVerts.1 ha
  obtain ⟨q, hq⟩ := hS u hu v hv
  exact hq a (path_sub_walk hF hp a hap)

lemma conn_of_center {F : SimpleGraph (Fin n)} {S : Finset (Fin n)} (c : Fin n)
    (h : ∀ u ∈ S, ∃ p : F.Walk u c, ∀ a ∈ p.support, a ∈ S) : Conn F S := by
  intro u hu v hv
  obtain ⟨p, hp⟩ := h u hu
  obtain ⟨q, hq⟩ := h v hv
  refine ⟨p.append q.reverse, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  exact ha.elim (hp a) (hq a)

lemma conn_reach (F H : SimpleGraph (Fin n)) (hHF : H ≤ F) (x : Fin n) (S : Finset (Fin n))
    (hS : ∀ v, v ∈ S ↔ H.Reachable x v) : Conn F S := by
  classical
  refine conn_of_center x (fun u hu => ?_)
  obtain ⟨p⟩ := ((hS u).1 hu).symm
  refine ⟨p.mapLe hHF, fun a ha => ?_⟩
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
  exact (hS a).2 (((hS u).1 hu).trans ⟨p.takeUntil a ha⟩)

lemma conn_verts (F : SimpleGraph (Fin n)) (μ : Molecule n) : Conn F (μ.verts F) := by
  cases μ with
  | normal x y =>
    exact conn_reach F (F.deleteEdges {s(x, y)}) (SimpleGraph.deleteEdges_le _) x _ (fun v => by simp [Molecule.verts])
  | special r =>
    exact conn_reach F F le_rfl r _ (fun v => by simp [Molecule.verts])

lemma conn_pathVerts {F : SimpleGraph (Fin n)} (x y : Fin n) : F.IsAcyclic → Conn F (pathVerts F x y) := by
  classical
  intro hF u hu v hv
  obtain ⟨p, hp, hup⟩ := mem_pathVerts.1 hu
  have hvp : v ∈ p.support := by
    obtain ⟨p', hp', hvp'⟩ := mem_pathVerts.1 hv
    exact path_sub_walk hF hp' v hvp'
  refine ⟨(p.takeUntil u hup).reverse.append (p.takeUntil v hvp), fun a ha => ?_⟩
  refine mem_pathVerts.2 ⟨p, hp, ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at ha
  rcases ha with ha | ha
  · exact p.support_takeUntil_subset hup ha
  · exact p.support_takeUntil_subset hvp ha

def Inv (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) (Q : Finset (Finset (Fin n))) : Prop :=
  (∀ R ∈ Q, R ⊆ T ∧ Conn F R ∧ R.Nonempty) ∧
  (∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R') ∧
  (∀ u ∈ T, Slack k F u → ∃ R ∈ Q, u ∈ R)

lemma inv_init (F : SimpleGraph (Fin n)) (k : ℕ) (T : Finset (Fin n)) :
    Inv F k T (regionInit k F T) := by
  classical
  have hm : ∀ R, R ∈ regionInit k F T ↔ ∃ u, (u ∈ T ∧ Slack k F u) ∧ {u} = R := by
    intro R; simp [regionInit]
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨u, ⟨hu, _⟩, rfl⟩ := (hm R).1 hR
    refine ⟨by simpa using hu, ?_, Finset.singleton_nonempty u⟩
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst a; subst b
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · intro R hR R' hR' a ha ha'
    obtain ⟨u, _, rfl⟩ := (hm R).1 hR
    obtain ⟨u', _, rfl⟩ := (hm R').1 hR'
    rw [Finset.mem_singleton] at ha ha'
    rw [← ha, ← ha']
  · intro u hu hs
    exact ⟨{u}, (hm _).2 ⟨u, ⟨hu, hs⟩, rfl⟩, by simp⟩

lemma inv_step {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {T : Finset (Fin n)}
    (hT : Conn F T) {Q Q' : Finset (Finset (Fin n))} (h : Inv F k T Q) (hs : RegionStep G F Q Q') :
    Inv F k T Q' := by
  classical
  obtain ⟨x, y, R1, R2, h1, h2, _, hx, hy, _, rfl⟩ := hs
  obtain ⟨hA, hB, hC⟩ := h
  have hxT : x ∈ T := (hA R1 h1).1 hx
  have hyT : y ∈ T := (hA R2 h2).1 hy
  set P := pathVerts F x y with hP
  set U := (Q.filter fun R => (R ∩ P).Nonempty).biUnion id ∪ P with hU
  have hPT : P ⊆ T := pathVerts_sub_conn hF hT hxT hyT
  have hPc : Conn F P := conn_pathVerts x y hF
  have hxP : x ∈ P := by
    obtain ⟨q, _⟩ := hT x hxT y hyT
    exact mem_pathVerts.2 ⟨(q.toPath : F.Walk x y), q.toPath.2, SimpleGraph.Walk.start_mem_support _⟩
  have hmemU : ∀ a, a ∈ U ↔ (∃ R ∈ Q, (R ∩ P).Nonempty ∧ a ∈ R) ∨ a ∈ P := by
    intro a
    simp only [hU, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, id]
    constructor
    · rintro (⟨R, ⟨h1, h2⟩, h3⟩ | h)
      exacts [Or.inl ⟨R, h1, h2, h3⟩, Or.inr h]
    · rintro (⟨R, h1, h2, h3⟩ | h)
      exacts [Or.inl ⟨R, ⟨h1, h2⟩, h3⟩, Or.inr h]
  have hUc : Conn F U := by
    refine conn_of_center x (fun u hu => ?_)
    have fromP : ∀ b ∈ P, ∃ p : F.Walk b x, ∀ a ∈ p.support, a ∈ U := by
      intro b hb
      obtain ⟨p, hp⟩ := hPc b hb x hxP
      exact ⟨p, fun a ha => (hmemU a).2 (Or.inr (hp a ha))⟩
    rcases (hmemU u).1 hu with ⟨R, hR, hne, huR⟩ | huP
    · obtain ⟨b, hb⟩ := hne
      rw [Finset.mem_inter] at hb
      obtain ⟨p, hp⟩ := (hA R hR).2.1 u huR b hb.1
      obtain ⟨q, hq⟩ := fromP b hb.2
      refine ⟨p.append q, fun a ha => ?_⟩
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).1 ha with ha | ha
      · exact (hmemU a).2 (Or.inl ⟨R, hR, ⟨b, Finset.mem_inter.2 hb⟩, hp a ha⟩)
      · exact hq a ha
    · exact fromP u huP
  have hUT : U ⊆ T := by
    intro a ha
    rcases (hmemU a).1 ha with ⟨R, hR, _, haR⟩ | haP
    exacts [(hA R hR).1 haR, hPT haP]
  have hdis : ∀ R ∈ Q, ¬ (R ∩ P).Nonempty → ∀ a ∈ U, a ∈ R → False := by
    intro R hR hne a haU haR
    rcases (hmemU a).1 haU with ⟨R', hR', hne', haR'⟩ | haP
    · have := hB R' hR' R hR a haR' haR
      exact hne (this ▸ hne')
    · exact hne ⟨a, Finset.mem_inter.2 ⟨haR, haP⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    rcases Finset.mem_insert.1 hR with rfl | hR
    · exact ⟨hUT, hUc, ⟨x, (hmemU x).2 (Or.inr hxP)⟩⟩
    · exact hA R (Finset.mem_filter.1 hR).1
  · intro R hR R' hR' a ha ha'
    rcases Finset.mem_insert.1 hR with h | h <;> rcases Finset.mem_insert.1 hR' with h' | h'
    · rw [h, h']
    · rw [h] at ha
      exact (hdis R' (Finset.mem_filter.1 h').1 (Finset.mem_filter.1 h').2 a ha ha').elim
    · rw [h'] at ha'
      exact (hdis R (Finset.mem_filter.1 h).1 (Finset.mem_filter.1 h).2 a ha' ha).elim
    · exact hB R (Finset.mem_filter.1 h).1 R' (Finset.mem_filter.1 h').1 a ha ha'
  · intro u hu hs
    obtain ⟨R, hR, huR⟩ := hC u hu hs
    by_cases hne : (R ∩ P).Nonempty
    · exact ⟨U, Finset.mem_insert_self _ _, (hmemU u).2 (Or.inl ⟨R, hR, hne, huR⟩)⟩
    · exact ⟨R, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hR, hne⟩), huR⟩

structure RegFacts (F : SimpleGraph (Fin n)) (k : ℕ) (M : Finset (Molecule n))
    (Q : Finset (Finset (Fin n))) : Prop where
  mol : ∀ R ∈ Q, ∃ μ ∈ M, R ⊆ μ.verts F
  conn : ∀ R ∈ Q, Conn F R
  nonempty : ∀ R ∈ Q, R.Nonempty
  disj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R'
  slack : ∀ μ ∈ M, ∀ u ∈ μ.verts F, Slack k F u → ∃ R ∈ Q, u ∈ R

lemma regFacts {G F : SimpleGraph (Fin n)} (hF : F.IsAcyclic) {k : ℕ} {M : Finset (Molecule n)}
    {Q : Finset (Finset (Fin n))} (hM : IsMolDecomp F M) (h : IsRegionsOf G F k M Q) :
    RegFacts F k M Q := by
  classical
  obtain ⟨Qm, hQm, rfl⟩ := h
  have hinv : ∀ μ ∈ M, Inv F k (μ.verts F) (Qm μ) := by
    intro μ hμ
    have h := (hQm μ hμ).1
    generalize Qm μ = Z at h ⊢
    induction h with
    | refl => exact inv_init _ _ _
    | tail _ hs ih => exact inv_step hF (conn_verts F μ) ih hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ⟨μ, hμ, ((hinv μ hμ).1 R h).1⟩
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.1
  · intro R hR
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    exact ((hinv μ hμ).1 R h).2.2
  · intro R hR R' hR' a ha ha'
    obtain ⟨μ, hμ, h⟩ := Finset.mem_biUnion.1 hR
    obtain ⟨ν, hν, h'⟩ := Finset.mem_biUnion.1 hR'
    have hμν : μ = ν := by
      by_contra hne
      exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne)
        (((hinv μ hμ).1 R h).1 ha) (((hinv ν hν).1 R' h').1 ha')
    subst hμν
    exact (hinv μ hμ).2.1 R h R' h' a ha ha'
  · intro μ hμ u hu hs
    obtain ⟨R, hR, huR⟩ := (hinv μ hμ).2.2 u hu hs
    exact ⟨R, Finset.mem_biUnion.2 ⟨μ, hμ, hR⟩, huR⟩

/-! ### Flows from a family of `s`–`t` walks -/

section
variable {α : Type} [DecidableEq α]

end

/-! ### Rooted forests -/

lemma mol_unique {F : SimpleGraph (Fin n)} {M : Finset (Molecule n)} (hM : IsMolDecomp F M)
    {μ ν : Molecule n} (hμ : μ ∈ M) (hν : ν ∈ M) {v : Fin n} (h : v ∈ μ.verts F)
    (h' : v ∈ ν.verts F) : μ = ν := by
  by_contra hne
  exact Finset.disjoint_left.1 (hM.2.1 μ hμ ν hν hne) h h'

/-! ### Counting in forests -/

/-! ### The explicit flow -/

end MinDegST.AddOne.Dev.L169

namespace MinDegST.AddOne

end MinDegST.AddOne

end

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

end natRules

end MinDegST.RAM
end

section
/-! Calling an arbitrary deterministic program of the mission's RAM as a subroutine. -/

set_option autoImplicit false

namespace MinDegST.Sim

open CongruencyTU MinDegST.AddOne MinDegST.RAM MinDegST.Chains Function

def toOp : Instr → Op
  | .const d c => .const d c
  | .copy d s => .copy d s
  | .add d a b => .add d a b
  | .sub d a b => .sub d a b
  | .mul d a b => .mul d a b
  | .div d a b => .div d a b
  | .mod d a b => .mod d a b
  | .jle a b t => .jle a b t
  | .load d a => .load d a
  | .store a s => .store a s
  | .coin _ => .halt
  | .query _ => .halt
  | .halt => .halt

variable {P : CongruencyTU.Program} {I : List ℤ}

abbrev runD (P : CongruencyTU.Program) (I : List ℤ) (t : ℕ) : State :=
  CongruencyTU.run P noOracle noCoins I t

def start (I : List ℤ) : St := ⟨0, (initState I).reg⟩

lemma isHalt_iff (hP : Deterministic P) (s : State) :
    isHalt (P.map toOp) ⟨s.pc, s.reg⟩ ↔ isHalted P s = true := by
  unfold isHalt isHalted
  simp only [List.getElem?_map]
  cases h : P[s.pc]? with
  | none => simp
  | some i =>
    have hm := List.mem_of_getElem? h
    cases i with
    | coin d => exact absurd hm (hP.1 d)
    | query a => exact absurd hm (hP.2 a)
    | _ => simp [toOp]

lemma step_eq (hP : Deterministic P) (s : State) :
    stepOp (P.map toOp) ⟨s.pc, s.reg⟩ =
      ⟨(step P noOracle noCoins s).pc, (step P noOracle noCoins s).reg⟩ ∧
    (step P noOracle noCoins s).cost = s.cost + (if isHalted P s then 0 else 1) := by
  unfold stepOp step isHalted
  simp only [List.getElem?_map]
  cases h : P[s.pc]? with
  | none => simp
  | some i =>
    have hm := List.mem_of_getElem? h
    cases i with
    | coin d => exact absurd hm (hP.1 d)
    | query a => exact absurd hm (hP.2 a)
    | _ => simp [toOp, St.set, State.setNext]

lemma iterate_eq (hP : Deterministic P) (t : ℕ) :
    (stepOp (P.map toOp))^[t] (start I) = ⟨(runD P I t).pc, (runD P I t).reg⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', ih, (step_eq hP _).1]
    rfl

lemma step_halted (s : State) (h : isHalted P s = true) : step P noOracle noCoins s = s := by
  unfold isHalted at h
  unfold step
  cases hs : P[s.pc]? with
  | none => rfl
  | some i =>
    rw [hs] at h
    cases i <;> simp_all

lemma run_stable {t u : ℕ} (h : isHalted P (runD P I t) = true) (htu : t ≤ u) :
    runD P I u = runD P I t := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u _ ih =>
    have : runD P I (u+1) = step P noOracle noCoins (runD P I u) := rfl
    rw [this, ih, step_halted _ h]

lemma cost_eq (hP : Deterministic P) (t : ℕ) (h : ∀ u < t, ¬ isHalted P (runD P I u) = true) :
    (runD P I t).cost = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : runD P I (t+1) = step P noOracle noCoins (runD P I t) := rfl
    rw [this, (step_eq hP _).2, ih (fun u hu => h u (by omega)), if_neg (h t (by omega))]

/-- `HaltsWithin` gives a halting step number within the budget. -/
lemma halting_step (hP : Deterministic P) {B : ℝ} {Good : List ℤ → Prop}
    (h : HaltsWithin P I B Good) :
    ∃ t : ℕ, (t:ℝ) ≤ B ∧ isHalted P (runD P I t) = true ∧ Good (outputOf (runD P I t)) := by
  classical
  obtain ⟨t, ht, hc, hg⟩ := h
  have ex : ∃ u, isHalted P (runD P I u) = true := ⟨t, ht⟩
  have h0 := Nat.find_spec ex
  have hle : Nat.find ex ≤ t := Nat.find_min' ex ht
  have e : runD P I t = runD P I (Nat.find ex) := run_stable h0 hle
  refine ⟨Nat.find ex, ?_, h0, e ▸ hg⟩
  have : (runD P I t).cost = Nat.find ex := by
    rw [e]; exact cost_eq hP _ (fun u hu => Nat.find_min ex hu)
  rw [← this]
  exact hc

/-- A bound on the static addresses, constants, jump targets and the length of a program. -/
def Op.size : Op → ℕ
  | .const d c => d + c.natAbs
  | .copy d s => d + s
  | .add d a b => d + a + b
  | .sub d a b => d + a + b
  | .mul d a b => d + a + b
  | .div d a b => d + a + b
  | .mod d a b => d + a + b
  | .jle a b t => a + b + t
  | .load d a => d + a
  | .store a s => a + s
  | .halt => 0

lemma Op.fits_of_size {o : Op} {V : ℕ} (h : o.size ≤ V) : o.Fits V := by
  cases o <;> simp only [Op.size, Op.Fits] at * <;> omega

/-- The constant of a program: every bound `V ≥ progSize P` may be used to call it. -/
def progSize (P : CongruencyTU.Program) : ℕ :=
  P.length + ((P.map toOp).map Op.size).sum

lemma fits_prog {V : ℕ} (h : progSize P ≤ V) :
    (P.map toOp).length ≤ V ∧ ∀ o ∈ P.map toOp, o.Fits V := by
  unfold progSize at h
  refine ⟨by simp; omega, fun o ho => Op.fits_of_size ?_⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Op.size) ho)
  omega

/-- The statement that calls `P`; sixteen scratch registers start at `R`. -/
def call (R : ℕ) (P : CongruencyTU.Program) : Stmt := sim R (P.map toOp)

/-- The state of the scratch registers and the input block before a call. -/
structure Ready (R b V T : ℕ) (I : List ℤ) (σ : Regs) : Prop where
  hB : σ R = b
  hV : σ (R+6) = V
  hT : σ (R+5) = T
  hI : ∀ j ≤ V, σ (b+j) = (initState I).reg j

/-- **Clocked, bound-checked call** (no assumption on `P`'s behaviour on `I`). Status `1`: `P`
halted on `I` after `t ≤ T` steps, and the block holds its registers (so its output). Status `2`:
`P` does not halt within `T` steps with all registers bounded by `V`. -/
theorem call_clocked {R b V T Vo : ℕ} {σ : Regs} (hP : Deterministic P)
    (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo) (hsize : progSize P ≤ V) (hT : T ≤ Vo)
    (hI : ∀ j, ((initState I).reg j).natAbs ≤ V) (hr : Ready R b V T I σ) :
    Runs Vo (call R P) σ (fun k σ' =>
      Frame R b V σ σ' ∧
      ((σ' (R+4) = 1 ∧ ∃ t ≤ T, isHalted P (runD P I t) = true ∧
          (∀ u < t, ¬ isHalted P (runD P I u) = true) ∧
          (∀ u ≤ t, ∀ j, ((runD P I u).reg j).natAbs ≤ V) ∧
          k ≤ (4 * P.length + 48) * (t+1) + 5 ∧ ∀ j ≤ V, σ' (b+j) = (runD P I t).reg j) ∨
       (σ' (R+4) = 2 ∧
          (¬ ∃ t ≤ T, isHalted P (runD P I t) = true ∧
            ∀ u ≤ t, ∀ j, ((runD P I u).reg j).natAbs ≤ V) ∧
          k ≤ (4 * P.length + 48) * (T+1) + 5))) := by
  obtain ⟨hlen, hfit⟩ := fits_prog hsize
  have key : ∀ t, Halts (P.map toOp) V ⟨0, (initState I).reg⟩ t ↔
      (isHalted P (runD P I t) = true ∧ ∀ u ≤ t, ∀ j, ((runD P I u).reg j).natAbs ≤ V) := by
    intro t
    have e : ∀ u, (stepOp (P.map toOp))^[u] ⟨0, (initState I).reg⟩ =
        ⟨(runD P I u).pc, (runD P I u).reg⟩ := fun u => iterate_eq hP u
    unfold Halts Bd
    simp only [e, isHalt_iff hP]
  refine r_mono (sim_spec hb hVo hlen hfit hT _ hI σ hr.hB hr.hV hr.hT hr.hI)
    (fun k σ' h => ?_)
  obtain ⟨hfr, h | h⟩ := h
  · obtain ⟨hst, t, ht, hh, hmin, hk, hm⟩ := h
    rw [List.length_map] at hk
    obtain ⟨h1, h2⟩ := (key t).mp hh
    have hmin' : ∀ u < t, ¬ isHalted P (runD P I u) = true := by
      intro u hu hc
      refine hmin u hu ?_
      rw [show (⟨0, (initState I).reg⟩ : St) = start I from rfl, iterate_eq hP u, isHalt_iff hP]
      exact hc
    refine ⟨hfr, Or.inl ⟨hst, t, ht, h1, hmin', h2, hk, fun j hj => ?_⟩⟩
    rw [hm j hj]
    exact congrArg (fun s : St => s.mem j) (iterate_eq hP t)
  · obtain ⟨hst, hno, hk⟩ := h
    rw [List.length_map] at hk
    exact ⟨hfr, Or.inr ⟨hst, fun ⟨t, ht, H⟩ => hno ⟨t, ht, (key t).mpr H⟩, hk⟩⟩

/-- **Call of a program with a guarantee.** If on `I` the program stays within `V` and
`HaltsWithin` holds with bound `B ≤ T`, the call succeeds, costs `O(B+1)` (whatever the budget
`T`), and leaves a good output in the block. -/
theorem call_spec {R b V T Vo : ℕ} {σ : Regs} {B : ℝ} {Good : List ℤ → Prop}
    (hP : Deterministic P) (hb : R + 16 ≤ b) (hVo : b + V * V + 2 * V + 2 ≤ Vo)
    (hsize : progSize P ≤ V) (hT : T ≤ Vo) (hBT : B ≤ T)
    (hbd : ∀ t j, ((runD P I t).reg j).natAbs ≤ V) (hh : HaltsWithin P I B Good)
    (hr : Ready R b V T I σ) :
    Runs Vo (call R P) σ (fun k σ' =>
      Frame R b V σ σ' ∧ σ' (R+4) = 1 ∧ (k : ℝ) ≤ (4 * P.length + 48) * (B+1) + 5 ∧
        ∃ s : State, (∀ j, (s.reg j).natAbs ≤ V) ∧ (∀ j ≤ V, σ' (b+j) = s.reg j) ∧
          Good (outputOf s)) := by
  obtain ⟨t0, ht0, hhalt, hgood⟩ := halting_step hP hh
  have ht0T : t0 ≤ T := by exact_mod_cast le_trans ht0 hBT
  refine r_mono (call_clocked hP hb hVo hsize hT (fun j => hbd 0 j) hr) (fun k σ' h => ?_)
  obtain ⟨hfr, h | h⟩ := h
  · obtain ⟨hst, t, _, h1, hmin, _, hk, hm⟩ := h
    have htt : t ≤ t0 := not_lt.mp fun hc => hmin t0 hc hhalt
    have e : runD P I t = runD P I t0 := by
      rcases le_total t t0 with h | h
      · exact (run_stable h1 h).symm
      · exact run_stable hhalt h
    refine ⟨hfr, hst, ?_, runD P I t0, hbd t0, fun j hj => e ▸ hm j hj, hgood⟩
    have h2 : k ≤ (4 * P.length + 48) * (t0+1) + 5 :=
      le_trans hk (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 5)
    have h3 : (k:ℝ) ≤ (4 * P.length + 48) * ((t0:ℝ)+1) + 5 := by exact_mod_cast h2
    refine le_trans h3 (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    linarith
  · exact absurd ⟨t0, ht0T, hhalt, fun u _ j => hbd u j⟩ h.2.1

end MinDegST.Sim
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace MinDegST.Enc

open MinDegST.RAM Function

end MinDegST.Enc
end

section
set_option autoImplicit false

namespace MinDegST.L161

open CongruencyTU MinDegST.AddOne MinDegST.RAM MinDegST.Enc MinDegST.Sim Function

lemma runD_zero (P : CongruencyTU.Program) (I : List ℤ) : runD P I 0 = initState I := rfl

lemma init_le {P : CongruencyTU.Program} {l : List ℕ} {W : ℕ}
    (h : ∀ t j, ((runD P (Z l) t).reg j).natAbs ≤ W) : l.length ≤ W ∧ ∀ x ∈ l, x ≤ W := by
  have h0 := h 0
  rw [runD_zero] at h0
  constructor
  · have := h0 0
    simpa [initState] using this
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := h0 (i + 1)
    simpa [initState, hi] using this

lemma initState_block {l : List ℕ} {σ : Regs} {b W : ℕ} (h0 : σ b = (l.length : ℤ))
    (h : Seg σ (b + 1) l) (hz : ∀ j, l.length < j → j ≤ W → σ (b + j) = 0) :
    ∀ j ≤ W, σ (b + j) = (initState (Z l)).reg j := by
  intro j hj
  cases j with
  | zero => simpa [initState] using h0
  | succ i =>
    by_cases hi : i < l.length
    · have := h i hi
      rw [show b + (i + 1) = b + 1 + i by omega, this]
      simp [initState, hi]
    · rw [hz (i + 1) (by omega) hj]
      simp [initState, List.getD_eq_default, Nat.le_of_not_lt hi]

lemma block_out {s : State} {σ : Regs} {b W : ℕ} {l : List ℕ} (hW : ∀ j, (s.reg j).natAbs ≤ W)
    (hb : ∀ j ≤ W, σ (b + j) = s.reg j) (ho : outputOf s = Z l) (hl : l ≠ []) :
    σ b = (l.length : ℤ) ∧ Seg σ (b + 1) l ∧ l.length ≤ W ∧ (∀ x ∈ l, x ≤ W) := by
  have len : (s.reg 0).toNat = l.length := by
    have := congrArg List.length ho
    simpa [outputOf, readBlock] using this
  have lpos : 0 < l.length := List.length_pos_of_ne_nil hl
  have r0 : s.reg 0 = (l.length : ℤ) := by omega
  have lW : l.length ≤ W := by
    have := hW 0
    rw [r0] at this
    simpa using this
  have val : ∀ i (hi : i < l.length), s.reg (i + 1) = (l[i] : ℤ) := by
    intro i hi
    have h1 : (outputOf s)[i]? = (Z l)[i]? := by rw [ho]
    unfold outputOf readBlock at h1
    rw [len] at h1
    simpa [hi, Nat.add_comm] using h1
  refine ⟨?_, ?_, lW, fun x hx => ?_⟩
  · have := hb 0 (Nat.zero_le _)
    rw [Nat.add_zero] at this
    rw [this, r0]
  · intro i hi
    rw [show b + 1 + i = b + (i + 1) by omega, hb (i + 1) (by omega)]
    exact val i hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := hW (i + 1)
    rw [val i hi] at this
    simpa using this

/-- The hypotheses on a subroutine call. -/
structure Sub (P : CongruencyTU.Program) (W T : ℕ) (I : List ℕ) (Bd : ℝ)
    (Good : List ℤ → Prop) : Prop where
  det : Deterministic P
  size : progSize P ≤ W
  bd : ∀ t j, ((runD P (Z I) t).reg j).natAbs ≤ W
  halts : HaltsWithin P (Z I) Bd Good
  clock : Bd ≤ (T : ℝ)

lemma pairs_len (l : List (ℕ × ℕ)) : (pairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [pairs, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      at ih ⊢
    omega

theorem callSpec_of {P : CongruencyTU.Program} {W T : ℕ} {I : List ℕ} {Bd : ℝ}
    {Good : List ℤ → Prop} (s : Sub P W T I Bd Good) :
    CallSpec (call 100 P) P.length W T I ⌊Bd⌋₊ Good := by
  obtain ⟨t0, ht0, hg⟩ := s.halts
  have bd0 : 0 ≤ Bd := le_trans (Nat.cast_nonneg _) hg.1
  have halts : HaltsWithin P (Z I) (⌊Bd⌋₊ : ℝ) Good :=
    ⟨t0, ht0, Nat.cast_le.2 (Nat.le_floor hg.1), hg.2⟩
  have clk : ((⌊Bd⌋₊ : ℕ) : ℝ) ≤ (T : ℝ) := le_trans (Nat.floor_le bd0) s.clock
  refine ⟨(init_le s.bd).1, (init_le s.bd).2, ?_⟩
  intro b V σ h100 h106 h105 hb hV hT h0 hI hz
  have ready : Ready 100 b W T (Z I) σ :=
    ⟨h100, h106, h105, initState_block h0 hI hz⟩
  refine r_mono (call_spec (R := 100) (b := b) (V := W) (T := T) (Vo := V) (B := (⌊Bd⌋₊ : ℝ))
    (Good := Good) s.det hb hV s.size hT clk s.bd halts ready) ?_
  rintro t σ' ⟨fr, -, ht, st, hW, hbl, hg'⟩
  refine ⟨by exact_mod_cast ht, fun y a b' => fr y (by omega), outputOf st, hg', fun l e hl => ?_⟩
  exact block_out hW hbl e hl

end MinDegST.L161
end

section
set_option autoImplicit false

namespace MinDegST.RAM
open CongruencyTU MinDegST.AddOne Function

/-! ## The compiler -/

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .seq s t => s.size + t.size
  | .ifle _ _ s t => s.size + t.size + 2
  | .whilelt _ _ body => body.size + 2
  | _ => 1

/-- Code for a statement placed at absolute address `base`; `jle 0 0` is the unconditional jump. -/
def Stmt.comp : ℕ → Stmt → Program
  | _, .skip => []
  | _, .const d c => [.const d c]
  | _, .copy d s => [.copy d s]
  | _, .add d a b => [.add d a b]
  | _, .sub d a b => [.sub d a b]
  | _, .mul d a b => [.mul d a b]
  | _, .div d a b => [.div d a b]
  | _, .mod d a b => [.mod d a b]
  | _, .load d a => [.load d a]
  | _, .store a s => [.store a s]
  | base, .seq s t => s.comp base ++ t.comp (base + s.size)
  | base, .ifle x y s t =>
      [.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2)
  | base, .whilelt x y body =>
      [.jle y x (base + body.size + 2)] ++ body.comp (base + 1) ++ [.jle 0 0 base]

/-- The whole program: the statement, then `halt`. -/
def program (s : Stmt) : Program := s.comp 0 ++ [.halt]

/-! ## Compiler correctness -/

/-- The machine state of a deterministic run. -/
def mk (pc : ℕ) (σ : Regs) (cost : ℕ) : State := ⟨pc, σ, 0, cost, 0, 0⟩

abbrev stepD (P : Program) : State → State := step P noOracle noCoins

/-- From registers `σ` at `pc`, `k` steps reach `σ'` at `pc'`; all registers on the way are
bounded by `V` provided the initial ones are. -/
def Reach (P : Program) (V : ℕ) (pc : ℕ) (σ : Regs) (k : ℕ) (pc' : ℕ) (σ' : Regs) : Prop :=
  Bounded V σ → Bounded V σ' ∧ ∀ c, (stepD P)^[k] (mk pc σ c) = mk pc' σ' (c + k) ∧
    ∀ t ≤ k, Bounded V ((stepD P)^[t] (mk pc σ c)).reg

theorem Reach.refl (P : Program) (V pc : ℕ) (σ : Regs) : Reach P V pc σ 0 pc σ := by
  intro hb
  refine ⟨hb, fun c => ⟨rfl, fun t ht => ?_⟩⟩
  obtain rfl : t = 0 := by omega
  exact hb

theorem Reach.trans {P : Program} {V pc₀ pc₁ pc₂ k₁ k₂ : ℕ} {σ₀ σ₁ σ₂ : Regs}
    (h₁ : Reach P V pc₀ σ₀ k₁ pc₁ σ₁) (h₂ : Reach P V pc₁ σ₁ k₂ pc₂ σ₂) :
    Reach P V pc₀ σ₀ (k₁ + k₂) pc₂ σ₂ := by
  intro hb
  obtain ⟨hb1, h1⟩ := h₁ hb
  obtain ⟨hb2, h2⟩ := h₂ hb1
  refine ⟨hb2, fun c => ?_⟩
  obtain ⟨e1, d1⟩ := h1 c
  obtain ⟨e2, d2⟩ := h2 (c + k₁)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [add_comm k₁ k₂, Function.iterate_add_apply, e1, e2, add_assoc, add_comm k₂ k₁]
  · by_cases h : t ≤ k₁
    · exact d1 t h
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + k₁ := ⟨t - k₁, by omega⟩
      rw [Function.iterate_add_apply, e1]
      exact d2 u (by omega)

theorem Reach.one {P : Program} {V pc pc' : ℕ} {σ σ' : Regs}
    (h : ∀ c, stepD P (mk pc σ c) = mk pc' σ' (c + 1))
    (hb' : Bounded V σ → Bounded V σ') : Reach P V pc σ 1 pc' σ' := by
  intro hb
  refine ⟨hb' hb, fun c => ⟨by simpa using h c, fun t ht => ?_⟩⟩
  rcases t with _ | t
  · exact hb
  · obtain rfl : t = 0 := by omega
    simp only [zero_add, Function.iterate_one, h c]
    exact hb' hb

theorem comp_length (s : Stmt) : ∀ base, (s.comp base).length = s.size := by
  induction s with
  | seq s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]
  | ifle x y s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]; omega
  | whilelt x y body ih => intro base; simp [Stmt.comp, Stmt.size, ih]
  | _ => intro base; simp [Stmt.comp, Stmt.size]

theorem get_head {P pre post l : Program} {base : ℕ} {ins : Instr}
    (hP : P = pre ++ (ins :: l) ++ post) (hpre : pre.length = base) : P[base]? = some ins := by
  subst hP hpre
  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

/-- One data instruction. -/
theorem reach_ins {P pre post : Program} {base d : ℕ} {ins : Instr} {V : ℕ} {σ : Regs} {v : ℤ}
    (hP : P = pre ++ [ins] ++ post) (hpre : pre.length = base)
    (hstep : ∀ c, P[base]? = some ins →
      stepD P (mk base σ c) = (mk base σ c).setNext d v)
    (hv : Bounded V σ → v.natAbs ≤ V) :
    Reach P V base σ 1 (base + 1) (Function.update σ d v) := by
  refine Reach.one (fun c => ?_) (fun hb => bounded_update hb d (hv hb))
  rw [hstep c (get_head hP hpre)]
  rfl

/-- One conditional jump. -/
theorem reach_jle {P : Program} {V base a b target : ℕ} {σ : Regs}
    (h : P[base]? = some (.jle a b target)) :
    Reach P V base σ 1 (if σ a ≤ σ b then target else base + 1) σ := by
  refine Reach.one (fun c => ?_) id
  simp [stepD, step, mk, h]
  congr

theorem sim {V : ℕ} {P : Program} {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    ∀ (base : ℕ) (pre post : Program), P = pre ++ s.comp base ++ post →
      pre.length = base → Reach P V base σ k (base + s.size) σ' := by
  induction h with
  | skip σ => intro base pre post _ _; exact Reach.refl _ _ _ _
  | const d c σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | copy d s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | add d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | sub d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mul d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | div d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mod d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | load d a σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb _)
  | store a s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ihs iht =>
    intro base pre post hP hpre
    have h1 := ihs base pre (t.comp (base + s.size) ++ post)
      (by rw [hP]; simp [Stmt.comp]) hpre
    have h2 := iht (base + s.size) (pre ++ s.comp base) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length])
    simpa [Stmt.size, add_assoc] using h1.trans h2
  | ifle_t x y s t σ σ' k hle _ ihs =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + t.size + 2) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_pos hle] at this
    have h1 := ihs (base + t.size + 2)
      (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)]) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length]; omega)
    have := h0.trans h1
    rw [show 1 + k = k + 1 by omega] at this
    rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
      simp [Stmt.size]; omega]
  | ifle_f x y s t σ σ' k hle _ iht =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg hle] at this
    have h1 := iht (base + 1) (pre ++ [Instr.jle x y (base + t.size + 2)])
      ([Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2) ++ post)
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)) ++
        (Instr.jle 0 0 (base + t.size + 2 + s.size) :: s.comp (base + t.size + 2)) ++
        post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)).length =
        base + 1 + t.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + t.size) σ' 1 (base + (Stmt.ifle x y s t).size) σ' := by
      have := reach_jle (V := V) (σ := σ') (get_head hP2 hl2)
      rw [if_pos (le_refl (σ' 0))] at this
      rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
        simp [Stmt.size]; omega]
    have := (h0.trans h1).trans h2
    rwa [show 1 + k + 1 = k + 2 by omega] at this
  | while_done x y body σ hlt =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
    rw [if_pos (not_lt.mp hlt)] at this
    rwa [show base + (Stmt.whilelt x y body).size = base + body.size + 2 by
      simp [Stmt.size]; omega]
  | while_step x y body σ σ₁ σ₂ k₁ k₂ hlt _ _ ihb ihr =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg (not_le.mpr hlt)] at this
    have h1 := ihb (base + 1) (pre ++ [Instr.jle y x (base + body.size + 2)])
      ([Instr.jle 0 0 base] ++ post) (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)) ++
        [Instr.jle 0 0 base] ++ post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)).length =
        base + 1 + body.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + body.size) σ₁ 1 base σ₁ := by
      have := reach_jle (V := V) (σ := σ₁) (get_head hP2 hl2)
      rwa [if_pos (le_refl (σ₁ 0))] at this
    have h3 := ihr base pre post hP hpre
    have := ((h0.trans h1).trans h2).trans h3
    rwa [show 1 + k₁ + 1 + k₂ = k₁ + k₂ + 2 by omega] at this

/-- Neither coins nor queries occur in compiled code. -/
theorem comp_det (s : Stmt) : ∀ base, ∀ i ∈ s.comp base,
    (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
  induction s with
  | skip => intro base i hi; simp [Stmt.comp] at hi
  | seq s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ihs _ i hi
    · exact iht _ i hi
  | ifle x y s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · subst hi; simp
    · exact iht _ i hi
    · subst hi; simp
    · exact ihs _ i hi
  | whilelt x y body ih =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · subst hi; simp
    · exact ih _ i hi
    · subst hi; simp
  | _ =>
    intro base i hi
    simp [Stmt.comp] at hi
    subst hi
    simp

theorem program_det (s : Stmt) :
    (∀ d, Instr.coin d ∉ program s) ∧ ∀ a, Instr.query a ∉ program s := by
  have key : ∀ i ∈ program s, (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
    intro i hi
    simp only [program, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact comp_det s 0 i hi
    · subst hi; simp
  exact ⟨fun d h => (key _ h).1 d rfl, fun a h => (key _ h).2 a rfl⟩

theorem run_eq_iterate (P : Program) (I : List ℤ) (t : ℕ) :
    run P noOracle noCoins I t = (stepD P)^[t] (initState I) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **Compiler correctness.** A terminating execution of cost `k` from the input registers is a
machine run that is halted after `k` steps with cost `k` and the same registers, and every register
at every step of the (infinite) run is bounded by `V`. -/
theorem program_correct {V k : ℕ} {s : Stmt} {I : List ℤ} {σ' : Regs}
    (hb : Bounded V (initState I).reg) (h : Exec V s (initState I).reg k σ') :
    isHalted (program s) (run (program s) noOracle noCoins I k) = true ∧
      (run (program s) noOracle noCoins I k).cost = k ∧
      (run (program s) noOracle noCoins I k).reg = σ' ∧
      ∀ t j, ((run (program s) noOracle noCoins I t).reg j).natAbs ≤ V := by
  have hR := sim (P := program s) h 0 [] [.halt] (by simp [program]) rfl
  obtain ⟨_, h1⟩ := hR hb
  obtain ⟨he, hd⟩ := h1 0
  have hinit : initState I = mk 0 (initState I).reg 0 := rfl
  have hk : run (program s) noOracle noCoins I k = mk s.size σ' k := by
    rw [run_eq_iterate, hinit, he]; simp
  have hhalt : (program s)[s.size]? = some .halt := by
    rw [program, List.getElem?_append_right (by rw [comp_length])]
    simp [comp_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk]; simp [isHalted, mk, hhalt]
  · rw [hk]; rfl
  · rw [hk]; rfl
  · intro t j
    by_cases ht : t ≤ k
    · rw [run_eq_iterate, hinit]; exact hd t ht j
    · have hfix : ∀ u, (stepD (program s))^[u] (mk s.size σ' k) = mk s.size σ' k := by
        intro u
        refine Function.iterate_fixed ?_ u
        simp [stepD, step, mk, hhalt]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + k := ⟨t - k, by omega⟩
      rw [run_eq_iterate, Function.iterate_add_apply, ← run_eq_iterate _ _ k, hk, hfix]
      have := hd k le_rfl
      rw [he] at this
      exact this j

def outputRegs (σ : Regs) : List ℤ := readBlock σ 0 (σ 0).toNat

theorem outputRegs_eq {σ : Regs} {l : List ℤ} (h0 : σ 0 = l.length)
    (h : ∀ i (hi : i < l.length), σ (i + 1) = l[i]) : outputRegs σ = l := by
  unfold outputRegs readBlock
  rw [h0, Int.toNat_natCast]
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, zero_add]
  rw [add_comm]
  exact h i h2

/-- The initial registers of an input of natural numbers below `M` are bounded. -/
theorem bounded_init {V : ℕ} (I : List ℤ) (hL : I.length ≤ V) (h : ∀ z ∈ I, z.natAbs ≤ V) :
    Bounded V (initState I).reg := by
  intro j
  simp only [initState]
  split_ifs
  · simpa using hL
  · rw [List.getD_eq_getElem?_getD]
    cases hj : I[j - 1]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? hj)

theorem deterministic_program (s : Stmt) : Deterministic (program s) := program_det s

end MinDegST.RAM
end

section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Classical

namespace MinDegST.AddOne.L161

open CongruencyTU MinDegST.AddOne MinDegST.RAM MinDegST.Enc MinDegST.Sim MinDegST.L161 MinDegST.Chains MinDegST.AddOne.Dev.L169

variable {n : ℕ}

def val2 (e : Fin n × Fin n) : ℕ × ℕ := (e.1.val, e.2.val)

def molT : Molecule n → ℕ × ℕ × ℕ
  | .normal x y => (0, x.val, y.val)
  | .special r => (1, r.val, r.val)

def src : Molecule n → Fin n
  | .normal x _ => x
  | .special r => r

lemma molT_src (μ : Molecule n) : (molT μ).2.1 = (src μ).val := by cases μ <;> rfl

lemma card_parts (W : Finset (Fin n)) (Q : Finset (Finset (Fin n)))
    (disj : ∀ R ∈ Q, ∀ R' ∈ Q, ∀ a ∈ R, a ∈ R' → R = R') (ne : ∀ R ∈ Q, R.Nonempty)
    (hW : ∀ w ∈ W, ∀ R ∈ Q, w ∉ R) : W.card + Q.card ≤ n := by
  have h1 : Q.card ≤ ∑ R ∈ Q, R.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun R hR => Finset.card_pos.2 (ne R hR))
  have h2 : (Q.biUnion id).card = ∑ R ∈ Q, R.card := by
    refine Finset.card_biUnion (fun R hR R' hR' ne' => ?_)
    rw [Function.onFun, Finset.disjoint_left]
    exact fun a h h' => ne' (disj R hR R' hR' a h h')
  have h3 : Disjoint W (Q.biUnion id) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨R, hR, haR⟩ := Finset.mem_biUnion.1 hb
    exact hW a ha R hR haR
  have h4 := Finset.card_le_univ (W ∪ Q.biUnion id)
  rw [Finset.card_union_of_disjoint h3, h2, Fintype.card_fin] at h4
  omega




/-! ## Components of a forest -/

lemma reach_delete {F F' : SimpleGraph (Fin n)} {u v : Fin n}
    (h : ∀ a b, F.Adj a b → F'.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) :
    ∀ {a b : Fin n}, F.Walk a b → F'.Reachable a b ∨ (F'.Reachable a u ∧ F'.Reachable v b) ∨
      (F'.Reachable a v ∧ F'.Reachable u b) := by
  intro a b p
  induction p with
  | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @cons a c b ad p ih =>
    rcases h a c ad with e | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with r | ⟨r1, r2⟩ | ⟨r1, r2⟩
      · exact Or.inl (e.reachable.trans r)
      · exact Or.inr (Or.inl ⟨e.reachable.trans r1, r2⟩)
      · exact Or.inr (Or.inr ⟨e.reachable.trans r1, r2⟩)
    · rcases ih with r | ⟨_, r2⟩ | ⟨_, r2⟩
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, r⟩)
      · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, r2⟩)
      · exact Or.inl r2
    · rcases ih with r | ⟨_, r2⟩ | ⟨_, r2⟩
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, r⟩)
      · exact Or.inl r2
      · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, r2⟩)

lemma cc_delete (F : SimpleGraph (Fin n)) (hF : F.IsAcyclic) {u v : Fin n} (h : F.Adj u v) :
    Nat.card (F.deleteEdges {s(u, v)}).ConnectedComponent =
      Nat.card F.ConnectedComponent + 1 := by
  set F' := F.deleteEdges {s(u, v)} with hF'
  have le : F' ≤ F := SimpleGraph.deleteEdges_le _
  have br : ¬ F'.Reachable u v :=
    SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hF h)
  have step : ∀ a b, F.Adj a b → F'.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b ab
    by_cases e : s(a, b) = s(u, v)
    · exact Or.inr (Sym2.eq_iff.1 e)
    · refine Or.inl ?_
      rw [hF', SimpleGraph.deleteEdges_adj]
      exact ⟨ab, by simpa using e⟩
  let φ : F'.ConnectedComponent → F.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE le)
  have φm : ∀ x, φ (F'.connectedComponentMk x) = F.connectedComponentMk x := fun x => rfl
  let ψ : F'.ConnectedComponent → Option F.ConnectedComponent := fun c =>
    if c = F'.connectedComponentMk v then none else some (φ c)
  have bij : Function.Bijective ψ := by
    constructor
    · intro c d e
      by_cases hc : c = F'.connectedComponentMk v
      · by_cases hd : d = F'.connectedComponentMk v
        · rw [hc, hd]
        · simp [ψ, hc, hd] at e
      by_cases hd : d = F'.connectedComponentMk v
      · simp [ψ, hc, hd] at e
      simp only [ψ, if_neg hc, if_neg hd, Option.some.injEq] at e
      revert hc hd e
      refine SimpleGraph.ConnectedComponent.ind₂ (fun x y hc hd e => ?_) c d
      rw [φm, φm] at e
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact e
      rcases reach_delete step p with r | ⟨_, r⟩ | ⟨r, _⟩
      · exact SimpleGraph.ConnectedComponent.sound r
      · exact (hd (SimpleGraph.ConnectedComponent.sound r.symm)).elim
      · exact (hc (SimpleGraph.ConnectedComponent.sound r)).elim
    · intro o
      cases o with
      | none => exact ⟨F'.connectedComponentMk v, if_pos rfl⟩
      | some C =>
        obtain ⟨x, rfl⟩ := C.exists_rep
        by_cases hx : F'.connectedComponentMk x = F'.connectedComponentMk v
        · refine ⟨F'.connectedComponentMk u, ?_⟩
          have ne : F'.connectedComponentMk u ≠ F'.connectedComponentMk v := fun c =>
            br (SimpleGraph.ConnectedComponent.exact c)
          simp only [ψ, if_neg ne, φm]
          refine congrArg some (SimpleGraph.ConnectedComponent.sound (h.reachable.trans ?_))
          exact (SimpleGraph.ConnectedComponent.exact hx).symm.mono le
        · exact ⟨F'.connectedComponentMk x, by simp only [ψ, if_neg hx, φm]; rfl⟩
  rw [Nat.card_eq_of_bijective ψ bij, Finite.card_option]

lemma forest_count (F : SimpleGraph (Fin n)) (hF : F.IsAcyclic) :
    numComponents F + F.edgeSet.ncard = n := by
  unfold numComponents
  induction h : F.edgeSet.ncard generalizing F with
  | zero =>
    have e : F = ⊥ := by
      rw [← SimpleGraph.edgeSet_eq_empty]
      exact (Set.ncard_eq_zero (Set.toFinite _)).1 h
    have : Function.Bijective (F.connectedComponentMk) := by
      refine ⟨fun a b c => ?_, fun C => C.exists_rep⟩
      have := SimpleGraph.ConnectedComponent.exact c
      rw [e, SimpleGraph.reachable_bot] at this
      exact this
    rw [← Nat.card_eq_of_bijective _ this]
    simp
  | succ m ih =>
    have : F.edgeSet.Nonempty := (Set.ncard_pos (Set.toFinite _)).1 (by omega)
    obtain ⟨e, he⟩ := this
    induction e using Sym2.ind with
    | _ u v =>
      have ad : F.Adj u v := he
      have card : (F.deleteEdges {s(u, v)}).edgeSet.ncard = m := by
        rw [SimpleGraph.edgeSet_deleteEdges, Set.ncard_diff_singleton_of_mem he]
        omega
      have := ih (F.deleteEdges {s(u, v)}) (hF.anti (SimpleGraph.deleteEdges_le _)) card
      rw [cc_delete F hF ad] at this
      omega

lemma forest_list (F : SimpleGraph (Fin n)) (hF : F.IsAcyclic) {l : List (Fin n × Fin n)}
    (h : IsEdgeListOf F l) : numComponents F + l.length = n := by
  have : F.edgeSet.ncard = l.length := by
    have e : F.edgeSet = ((l.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
      ext x
      rw [Finset.mem_coe, List.mem_toFinset]
      constructor
      · exact h.2.2 x
      · intro hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
        exact h.1 p hp
    rw [e, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.2.1, List.length_map]
  rw [← this]
  exact forest_count F hF

/-! ## Encodings -/

lemma pairs_enc (l : List (Fin n × Fin n)) : encPairs l = Z (Enc.pairs (l.map val2)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [encPairs, Enc.pairs, Z, val2, List.flatMap_cons, List.map_cons, List.map_append,
      List.map_nil] at ih ⊢
    rw [ih]

lemma mols_enc (lM : List (Molecule n)) : encMolecules lM = Z (molsL (lM.map molT)) := by
  have : lM.flatMap encMolecule = Z (triples (lM.map molT)) := by
    induction lM with
    | nil => rfl
    | cons a t ih =>
      simp only [triples, Z, List.flatMap_cons, List.map_cons, List.map_append] at ih ⊢
      rw [ih]
      cases a <;> rfl
  simp [encMolecules, molsL, Z, this]

lemma fam_enc (l : List (List (Fin n))) :
    encFamily l = Z (famEnc (l.map fun S => S.map Fin.val)) := by
  have : (l.flatMap fun S => (S.length : ℤ) :: S.map fun v => (v.val : ℤ)) =
      Z ((l.map fun S => S.map Fin.val).flatMap fun S => S.length :: S) := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [Z, List.flatMap_cons, List.map_cons, List.map_append] at ih ⊢
      rw [ih]
      simp [List.map_map, Function.comp_def]
  simp [encFamily, famEnc, Z, this]

lemma input_enc (es : List (Fin n × Fin n)) (k : ℕ) (fs : List (Fin n × Fin n)) :
    encForestInput n es k fs = Z (inp n k (es.map val2) (fs.map val2)) := by
  unfold encForestInput encGraph inp
  rw [pairs_enc, pairs_enc]
  simp [Z]

/-! ## Parameters -/

lemma theta_eq (f : ℕ) (hf : 0 < f) : ⌈(10 * n : ℝ) / (f : ℝ)⌉₊ = (10 * n + f - 1) / f := by
  set q := (10 * n + f - 1) / f with hq
  have h1 : f * q + (10 * n + f - 1) % f = 10 * n + f - 1 := Nat.div_add_mod _ _
  have h2 := Nat.mod_lt (10 * n + f - 1) hf
  have fr : (0 : ℝ) < f := by exact_mod_cast hf
  have up : 10 * n ≤ f * q := by omega
  have lo : f * q < 10 * n + f := by omega
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ fr, mul_comm (q : ℝ)]
    exact_mod_cast up
  · by_contra c
    have c' : ⌈(10 * n : ℝ) / (f : ℝ)⌉₊ + 1 ≤ q := by omega
    have h3 := Nat.le_ceil ((10 * n : ℝ) / (f : ℝ))
    rw [div_le_iff₀ fr] at h3
    have h4 : 10 * n ≤ ⌈(10 * n : ℝ) / (f : ℝ)⌉₊ * f := by exact_mod_cast h3
    have h5 := Nat.mul_le_mul_left f c'
    rw [Nat.mul_add, mul_one, mul_comm f ⌈(10 * n : ℝ) / (f : ℝ)⌉₊] at h5
    omega

lemma theta_up (F : SimpleGraph (Fin n)) (k θ : ℕ) (h : n ≤ θ) (M : Finset (Molecule n))
    (hM : IsThetaDecomp F k n M) : IsThetaDecomp F k θ M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM
  have small : ∀ v : Fin n, ((Molecule.special v).verts F).card ≤ 2 * n := fun v => by
    have := Finset.card_le_univ ((Molecule.special v).verts F)
    rw [Fintype.card_fin] at this
    omega
  refine ⟨h1, fun v _ => h2 v (small v), fun r hr => le_trans (h3 r hr) (by omega), h4,
    fun x y hxy => le_trans (h5 x y hxy) h, fun x y _ _ ⟨v, _, free⟩ => ?_⟩
  obtain ⟨r, hr, reach⟩ := h2 v (small v)
  exact (free ⟨_, hr, by simpa [Molecule.verts] using reach.symm⟩).elim

lemma size_bd {x w s : ℕ} (h : Nat.size x ≤ w * (1 + Nat.log2 (2 + s))) :
    x ≤ (2 * (s + 2)) ^ w := by
  have h1 : x < 2 ^ (w * (1 + Nat.log2 (2 + s))) := Nat.size_le.1 h
  have h2 : 2 ^ Nat.log2 (2 + s) ≤ 2 + s := Nat.log2_self_le (by omega)
  have h3 : 2 ^ (1 + Nat.log2 (2 + s)) ≤ 2 * (s + 2) := by
    rw [pow_add, pow_one]; omega
  rw [mul_comm, pow_mul] at h1
  exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_left h3 _))

lemma size_poly {x K d s : ℕ} (h : x ≤ K * (s + 2) ^ d) :
    Nat.size x ≤ (Nat.size K + d) * (1 + Nat.log2 (2 + s)) := by
  set l := Nat.log2 (2 + s) with hl
  have h1 : 2 + s < 2 ^ (1 + l) := by
    rw [Nat.add_comm 1 l, hl]; exact Nat.lt_log2_self
  have h2 : (s + 2) ^ d ≤ 2 ^ ((1 + l) * d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by omega) _
  have h3 : K < 2 ^ Nat.size K := Nat.lt_size_self K
  have : x < 2 ^ (Nat.size K + (1 + l) * d) := by
    rw [pow_add]
    refine lt_of_le_of_lt (le_trans h (Nat.mul_le_mul_left _ h2)) ?_
    exact Nat.mul_lt_mul_of_pos_right h3 (Nat.pow_pos (by omega))
  refine le_trans (Nat.size_le.2 this) ?_
  nlinarith [Nat.zero_le (Nat.size K * l), Nat.zero_le d]

def degD (C : Consts) : ℕ := 4 * C.w1 + 4 * C.w2 + C.e + 4

def coefK (C : Consts) : ℕ :=
  4 * (1000 + C.s1 + C.s2) + (1 + C.s1) ^ 2 + (1 + C.s2) ^ 2 + 2 * C.N1 + 2 * C.N2 + 5000

lemma bigV_le (C : Consts) {n m a k L B V1 V2 b1 b2 H : ℕ}
    (z : Sizes C n m a L B V1 V2 b1 b2 H) (n2 : 2 ≤ n) (an : a < n) (kn : k < n) :
    bigV C n m k V1 V2 H ≤ coefK C * (n + m + 2) ^ degD C := by
  obtain ⟨eL, eB, e1, e2, e3, e4, e5⟩ := z
  obtain ⟨X, hX⟩ : ∃ X, X = n + m + 2 := ⟨_, rfl⟩
  rw [← hX]
  set Y := X ^ degD C with hY
  have X4 : 4 ≤ X := by omega
  have pw : ∀ i, i ≤ degD C → X ^ i ≤ Y := fun i hi => Nat.pow_le_pow_right (by omega) hi
  have X1 : X ≤ Y := by simpa using pw 1 (by unfold degD; omega)
  have X2 : X * X ≤ Y := by
    have := pw 2 (by unfold degD; omega)
    rwa [pow_two] at this
  have one : 1 ≤ Y := le_trans (by omega) X1
  have two : 2 ≤ X := by omega
  have b1p : 2 * n + 4 ≤ X ^ 2 := by
    have : 4 * X ≤ X * X := Nat.mul_le_mul_right _ X4
    rw [pow_two]; omega
  have b2p : 2 * (n + m) + 4 ≤ X ^ 2 := by
    have : 4 * X ≤ X * X := Nat.mul_le_mul_right _ X4
    rw [pow_two]; omega
  have v1 : ∀ i, 2 * C.w1 * i ≤ degD C → i = 1 ∨ i = 2 → V1 ^ i ≤ (1 + C.s1) ^ i * Y := by
    intro i hi _
    have h : V1 ≤ (1 + C.s1) * X ^ (2 * C.w1) := by
      rw [e1, pow_mul, Nat.add_mul, one_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left b1p _)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by omega))))
    refine le_trans (Nat.pow_le_pow_left h i) ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (pw _ hi)
  have v2 : ∀ i, 2 * C.w2 * i ≤ degD C → i = 1 ∨ i = 2 → V2 ^ i ≤ (1 + C.s2) ^ i * Y := by
    intro i hi _
    have h : V2 ≤ (1 + C.s2) * X ^ (2 * C.w2) := by
      rw [e2, pow_mul, Nat.add_mul, one_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left b2p _)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by omega))))
    refine le_trans (Nat.pow_le_pow_left h i) ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ (pw _ hi)
  have V11 := v1 1 (by unfold degD; omega) (Or.inl rfl)
  have V12 := v1 2 (by unfold degD; omega) (Or.inr rfl)
  have V21 := v2 1 (by unfold degD; omega) (Or.inl rfl)
  have V22 := v2 2 (by unfold degD; omega) (Or.inr rfl)
  rw [pow_one, pow_one] at V11 V21
  rw [pow_two V1] at V12
  rw [pow_two V2] at V22
  have Hle : H ≤ (1000 + C.s1 + C.s2) * Y := by
    have lin : B + L + 42 ≤ 998 * X := by omega
    have : H = B + L + 42 + V1 + V2 := by omega
    have h998 : B + L + 42 ≤ 998 * Y := le_trans lin (Nat.mul_le_mul_left _ X1)
    have e : (1000 + C.s1 + C.s2) * Y = 998 * Y + (1 + C.s1) * Y + (1 + C.s2) * Y := by ring
    omega
  have T : T2 C n m ≤ 2 * C.N2 * Y := by
    unfold T2
    have h : (m + 1) * (n + 2) ^ C.e ≤ X ^ (C.e + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h' := le_trans h (pw (C.e + 1) (by unfold degD; omega))
    have a1 : C.N2 * (m + 1) * (n + 2) ^ C.e ≤ C.N2 * Y := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ h'
    have a2 : C.N2 ≤ C.N2 * Y := Nat.le_mul_of_pos_right _ one
    have : 2 * C.N2 * Y = C.N2 * Y + C.N2 * Y := by ring
    omega
  have n1 : C.N1 * (n + 1) + C.N1 ≤ 2 * C.N1 * Y := by
    have a1 : C.N1 * (n + 1) ≤ C.N1 * Y := Nat.mul_le_mul_left _ (le_trans (by omega) X1)
    have a2 : C.N1 ≤ C.N1 * Y := Nat.le_mul_of_pos_right _ one
    have : 2 * C.N1 * Y = C.N1 * Y + C.N1 * Y := by ring
    omega
  have lin : 1000 * (n + m) + k + 2000 ≤ 3001 * Y := by
    have : 1000 * (n + m) + k + 2000 ≤ 3001 * X := by omega
    exact le_trans this (Nat.mul_le_mul_left _ X1)
  have sq : 8 * n * n ≤ 8 * Y := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul (by omega) (by omega)) X2)
  unfold bigV coefK
  have e : (4 * (1000 + C.s1 + C.s2) + (1 + C.s1) ^ 2 + (1 + C.s2) ^ 2 + 2 * C.N1 + 2 * C.N2 +
      5000) * Y = 4 * ((1000 + C.s1 + C.s2) * Y) + (1 + C.s1) ^ 2 * Y + (1 + C.s2) ^ 2 * Y +
      2 * C.N1 * Y + 2 * C.N2 * Y + 5000 * Y := by ring
  rw [e]
  omega

lemma log_bd (ε : ℝ) (hε : 0 < ε) (c : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 2 ≤ n → (Real.logb 2 ((n : ℝ) + 2)) ^ c ≤ M * (n : ℝ) ^ ε := by
  set δ := ε / (c + 1) with hδ
  have δpos : 0 < δ := by positivity
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A := (2 : ℝ) ^ δ / (δ * Real.log 2) with hA
  have Apos : 0 < A := by positivity
  refine ⟨A ^ c, pow_pos Apos _, fun n hn => ?_⟩
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0 : ℝ) < n := by linarith
  have h1 : Real.logb 2 ((n : ℝ) + 2) ≤ A * (n : ℝ) ^ δ := by
    have a : Real.log ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ δ / δ :=
      Real.log_le_rpow_div (by positivity) δpos
    have b : ((n : ℝ) + 2) ^ δ ≤ (2 : ℝ) ^ δ * (n : ℝ) ^ δ := by
      rw [← Real.mul_rpow (by norm_num) npos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) δpos.le
    unfold Real.logb
    rw [div_le_iff₀ l2, hA]
    refine le_trans a (le_trans (div_le_div_of_nonneg_right b δpos.le) (le_of_eq ?_))
    field_simp
  have h0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg one_lt_two (by linarith)
  refine le_trans (pow_le_pow_left₀ h0 h1 c) ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg Apos.le _)
  rw [← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul npos.le]
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end MinDegST.AddOne.L161

namespace MinDegST.AddOne.L161

open CongruencyTU MinDegST.AddOne MinDegST.RAM MinDegST.Enc MinDegST.Sim MinDegST.L161 MinDegST.Chains MinDegST.AddOne.Dev.L169

variable {n : ℕ}

/-- The hypotheses of the lemma on one instance. -/
structure Inst (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
    (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)) : Prop where
  conn : G.Connected
  els : IsEdgeListOf G es
  tree : HasSpanningTreeLE G k
  kn : k < n
  forest : IsForestOf G F
  feas : Feasible k F
  fls : IsEdgeListOf F fs
  two : 2 ≤ numComponents F

def PmOf (F : SimpleGraph (Fin n)) (k θ : ℕ) (ms : List (ℕ × ℕ × ℕ)) : Prop :=
  ∃ lM : List (Molecule n), lM.Nodup ∧ ms = lM.map molT ∧ IsThetaDecomp F k θ lM.toFinset

def QrOf (G F : SimpleGraph (Fin n)) (k : ℕ) (ms : List (ℕ × ℕ × ℕ)) (rg : List (List ℕ)) : Prop :=
  ∃ l𝓡 : List (List (Fin n)), rg = l𝓡.map (fun S => S.map Fin.val) ∧ (∀ S ∈ l𝓡, S.Nodup) ∧
    (l𝓡.map List.toFinset).Nodup ∧
    ∀ lM : List (Molecule n), ms = lM.map molT →
      IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset

lemma molT_inj : Function.Injective (molT (n := n)) := by
  intro a b h
  cases a <;> cases b <;> simp [molT, Fin.val_inj] at h
  · rw [h.1, h.2]
  · rw [h]

lemma regions_data {G F : SimpleGraph (Fin n)} {k : ℕ} (hF : F.IsAcyclic)
    {lM : List (Molecule n)} {l𝓡 : List (List (Fin n))} (hM : IsMolDecomp F lM.toFinset)
    (hnd : ∀ S ∈ l𝓡, S.Nodup) (hfam : (l𝓡.map List.toFinset).Nodup)
    (hR : IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset) :
    (∀ i j (hi : i < l𝓡.length) (hj : j < l𝓡.length) (v : Fin n), v ∈ l𝓡[i] → v ∈ l𝓡[j] → i = j) ∧
      l𝓡.length ≤ n ∧ (l𝓡.map List.length).sum ≤ n := by
  have rf := Dev.L169.regFacts hF hM hR
  have mem : ∀ i (hi : i < l𝓡.length), (l𝓡[i]).toFinset ∈ (l𝓡.map List.toFinset).toFinset :=
    fun i hi => List.mem_toFinset.2 (List.mem_map_of_mem (List.getElem_mem hi))
  have card := card_parts (n := n) ∅ _ rf.disj rf.nonempty (by simp)
  rw [Finset.card_empty, Nat.zero_add] at card
  refine ⟨fun i j hi hj v vi vj => ?_, ?_, ?_⟩
  · have e := rf.disj _ (mem i hi) _ (mem j hj) v (List.mem_toFinset.2 vi) (List.mem_toFinset.2 vj)
    exact (List.Nodup.getElem_inj_iff hfam (i := i) (j := j) (hi := by simpa using hi)
      (hj := by simpa using hj)).1 (by simpa using e)
  · rwa [List.toFinset_card_of_nodup hfam, List.length_map] at card
  · have h1 : (l𝓡.map List.length).sum =
        ∑ R ∈ (l𝓡.map List.toFinset).toFinset, R.card := by
      rw [List.sum_toFinset _ hfam, List.map_map]
      congr 1
      exact List.map_congr_left (fun S hS => (List.toFinset_card_of_nodup (hnd S hS)).symm)
    have h2 : ((l𝓡.map List.toFinset).toFinset.biUnion id).card =
        ∑ R ∈ (l𝓡.map List.toFinset).toFinset, R.card := by
      refine Finset.card_biUnion (fun R hR R' hR' ne => ?_)
      rw [Function.onFun, Finset.disjoint_left]
      exact fun a h h' => ne (rf.disj R hR R' hR' a h h')
    have h3 := Finset.card_le_univ ((l𝓡.map List.toFinset).toFinset.biUnion id)
    rw [Fintype.card_fin] at h3
    omega

lemma wf_of {G F : SimpleGraph (Fin n)} {k θ : ℕ} {es fs : List (Fin n × Fin n)}
    (h : Inst n G es k F fs) (n1 : 1 ≤ n) (a : fs.length ≤ n) {ms : List (ℕ × ℕ × ℕ)}
    {rg : List (List ℕ)} (hm : PmOf F k θ ms) (hr : QrOf G F k ms rg) :
    CWf ⟨n, k, es.map val2, fs.map val2, ms, rg⟩ := by
  obtain ⟨lM, mnd, rfl, hθ⟩ := hm
  obtain ⟨l𝓡, rfl, rnd, rfam, regs⟩ := hr
  have mol := hθ.1
  obtain ⟨disj, q, sum⟩ := regions_data h.forest.2 mol rnd rfam (regs lM rfl)
  have lt : ∀ (l : List (Fin n × Fin n)), ∀ e ∈ l.map val2, e.1 < n ∧ e.2 < n := by
    intro l e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.1 he
    exact ⟨p.1.isLt, p.2.isLt⟩
  have srcmem : ∀ μ : Molecule n, src μ ∈ μ.verts F := fun μ => by
    cases μ <;> simp [src, Molecule.verts]
  have srcnd : (lM.map src).Nodup := by
    refine (List.nodup_map_iff_inj_on mnd).2 (fun a ha b hb e => ?_)
    exact Dev.L169.mol_unique mol (List.mem_toFinset.2 ha) (List.mem_toFinset.2 hb) (srcmem a)
      (e ▸ srcmem b)
  have e2 : (lM.map molT).map (fun m => m.2.1) = (lM.map src).map Fin.val := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left (fun μ _ => molT_src μ)
  refine
    { n1 := n1, es := lt es, fs := lt fs, fsn := by simpa using a, ms := ?_, msnd := ?_,
      mslen := ?_, rgl := ?_, rgd := ?_, rgq := ?_, rgs := ?_ }
  · intro m hm
    obtain ⟨μ, _, rfl⟩ := List.mem_map.1 hm
    cases μ with
    | normal x y => exact ⟨x.isLt, y.isLt⟩
    | special r => exact ⟨r.isLt, r.isLt⟩
  · show ((lM.map molT).map (fun m => m.2.1)).Nodup
    rw [e2]; exact srcnd.map Fin.val_injective
  · show (lM.map molT).length ≤ n
    have := srcnd.length_le_card
    rwa [List.length_map, Fintype.card_fin, ← List.length_map molT] at this
  · intro S hS v hv
    obtain ⟨S', _, rfl⟩ := List.mem_map.1 hS
    obtain ⟨w, _, rfl⟩ := List.mem_map.1 hv
    exact w.isLt
  · intro i j hi hj v vi vj
    simp only [List.length_map] at hi hj
    simp only [List.getElem_map] at vi vj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 vi
    obtain ⟨b, hb, e⟩ := List.mem_map.1 vj
    rw [Fin.val_inj.1 e] at hb
    exact disj i j hi hj a ha hb
  · show (l𝓡.map fun S => S.map Fin.val).length ≤ n
    simpa using q
  · show ((l𝓡.map fun S => S.map Fin.val).map List.length).sum ≤ n
    rw [List.map_map]
    simpa [Function.comp_def] using sum

end MinDegST.AddOne.L161

namespace MinDegST.AddOne

open CongruencyTU MinDegST.RAM MinDegST.Enc MinDegST.Sim MinDegST.L161 MinDegST.AddOne.L161 MinDegST.Chains

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem _root_.MinDegST.AddOne.chk_lemma_16_1 :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (c : ℝ), Deterministic P ∧ 0 < c ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
        (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
        G.Connected → IsEdgeListOf G es → HasSpanningTreeLE G k → k < n →
        IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
          WordBounded P (encForestInput n es k fs) width (n + es.length)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
          (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)),
          G.Connected → IsEdgeListOf G es → HasSpanningTreeLE G k → k < n →
          IsForestOf G F → Feasible k F → IsEdgeListOf F fs → 2 ≤ numComponents F →
            HaltsWithin P (encForestInput n es k fs)
              (K * (es.length : ℝ) * (n : ℝ) ^ ε + K)
              (fun out => ∃ (lM : List (Molecule n)) (l𝓡 : List (List (Fin n)))
                  (lA : List (Chain n)),
                out = encMolecules lM ++ encFamily l𝓡 ++ encChains lA ∧
                lM.Nodup ∧
                IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ lM.toFinset ∧
                (∀ S ∈ l𝓡, S.Nodup) ∧ (l𝓡.map List.toFinset).Nodup ∧
                IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset ∧
                lA.Nodup ∧
                (∀ A ∈ lA, IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A) ∧
                c * (numComponents F : ℝ) ≤ (lA.length : ℝ)) := by
  obtain ⟨P3, w1, K3, det3, K3pos, h3⟩ := lemma_14_3
  obtain ⟨-, P6, w2, K6, e, det6, K6pos, h6⟩ := lemma_14_6
  obtain ⟨c9, c9pos, h9⟩ := lemma_16_9
  obtain ⟨C, hC⟩ : ∃ C : Consts, C = ⟨call 100 P3, call 100 P6, w1, w2, progSize P3, progSize P6,
      ⌈K3⌉₊, ⌈K6⌉₊, e⟩ := ⟨_, rfl⟩
  have cP3 : C.c3 = call 100 P3 := by rw [hC]
  have cP6 : C.c6 = call 100 P6 := by rw [hC]
  have cw1 : C.w1 = w1 := by rw [hC]
  have cw2 : C.w2 = w2 := by rw [hC]
  have cs1 : C.s1 = progSize P3 := by rw [hC]
  have cs2 : C.s2 = progSize P6 := by rw [hC]
  have cN1 : C.N1 = ⌈K3⌉₊ := by rw [hC]
  have cN2 : C.N2 = ⌈K6⌉₊ := by rw [hC]
  have ce : C.e = e := by rw [hC]
  set width := Nat.size (coefK C) + degD C with hwidth
  -- one run on one instance
  have key : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) (k : ℕ)
      (F : SimpleGraph (Fin n)) (fs : List (Fin n × Fin n)), Inst n G es k F fs →
      ∃ t : ℕ,
        isHalted (RAM.program (MinDegST.L161.main C))
          (run (RAM.program (MinDegST.L161.main C)) noOracle noCoins (encForestInput n es k fs) t)
            = true ∧
        ((run (RAM.program (MinDegST.L161.main C)) noOracle noCoins
          (encForestInput n es k fs) t).cost : ℝ) ≤
          (4 * P3.length + 48) * (K3 * n + K3 + 1) + (4 * P6.length + 48) *
            (K6 * es.length * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6 + 1) +
            ((5000 * (n + es.length) + w1 + w2 + e + 5000 : ℕ) : ℝ) ∧
        WordBounded (RAM.program (MinDegST.L161.main C)) (encForestInput n es k fs) width
          (n + es.length) ∧
        ∃ (lM : List (Molecule n)) (l𝓡 : List (List (Fin n))) (lA : List (Chain n)),
          outputOf (run (RAM.program (MinDegST.L161.main C)) noOracle noCoins
            (encForestInput n es k fs) t) = encMolecules lM ++ encFamily l𝓡 ++ encChains lA ∧
          lM.Nodup ∧
          IsThetaDecomp F k ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ lM.toFinset ∧
          (∀ S ∈ l𝓡, S.Nodup) ∧ (l𝓡.map List.toFinset).Nodup ∧
          IsRegionsOf G F k lM.toFinset (l𝓡.map List.toFinset).toFinset ∧
          lA.Nodup ∧
          (∀ A ∈ lA, IsAugmentingChain G F k lM.toFinset (l𝓡.map List.toFinset).toFinset A) ∧
          c9 / 2 * (numComponents F : ℝ) ≤ (lA.length : ℝ) := by
    intro n G es k F fs h
    have kn := h.kn
    have f2 := h.two
    have count := forest_list F h.forest.2 h.fls
    have n2 : 2 ≤ n := by omega
    have an : fs.length < n := by omega
    have fe : numComponents F = n - fs.length := by omega
    -- a connected graph has at least `n - 1` edges
    have nm : n ≤ es.length + 1 := by
      obtain ⟨T, Tle, Ttree⟩ := h.conn.exists_isTree_le
      have c1 := forest_count T Ttree.IsAcyclic
      have one : numComponents T = 1 := by
        unfold numComponents
        have := Ttree.isConnected.nonempty
        have : Subsingleton T.ConnectedComponent :=
          Ttree.isConnected.preconnected.subsingleton_connectedComponent
        have : Nonempty T.ConnectedComponent :=
          ⟨T.connectedComponentMk (Classical.arbitrary _)⟩
        exact Nat.card_of_subsingleton (Classical.arbitrary T.ConnectedComponent)
      have le : T.edgeSet.ncard ≤ es.length := by
        have sub : T.edgeSet ⊆ ((es.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
          intro x hx
          rw [Finset.mem_coe, List.mem_toFinset]
          exact h.els.2.2 x (SimpleGraph.edgeSet_mono Tle hx)
        refine le_trans (Set.ncard_le_ncard sub (Finset.finite_toSet _)) ?_
        rw [Set.ncard_coe_finset]
        exact le_trans (List.toFinset_card_le _) (by simp)
      omega
    set θ := thetaOf n fs.length with hθ
    have θ1 : 1 ≤ θ := by
      rw [hθ]
      unfold thetaOf
      refine le_min ((Nat.one_le_div_iff (by omega)).2 (by omega)) (by omega)
    have θn : θ ≤ n := Nat.min_le_right _ _
    set m := es.length with hm
    obtain ⟨L, hL⟩ : ∃ L, L = 4 + 2 * m + 2 * fs.length := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = 32 * (m + 2 * L) + 32 := ⟨_, rfl⟩
    obtain ⟨V1, hV1⟩ : ∃ V1, V1 = (2 * n + 4) ^ C.w1 + C.s1 := ⟨_, rfl⟩
    obtain ⟨V2, hV2⟩ : ∃ V2, V2 = (2 * (n + m) + 4) ^ C.w2 + C.s2 := ⟨_, rfl⟩
    obtain ⟨b1, hb1⟩ : ∃ b1, b1 = B + L + 40 := ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ : ∃ b2, b2 = b1 + V1 + 1 := ⟨_, rfl⟩
    obtain ⟨H, hH⟩ : ∃ H, H = b2 + V2 + 1 := ⟨_, rfl⟩
    have esl : (es.map val2).length = m := by simp [hm]
    have fsl : (fs.map val2).length = fs.length := by simp
    have sizes : Sizes C n (es.map val2).length (fs.map val2).length L B V1 V2 b1 b2 H := by
      rw [esl, fsl]; exact ⟨hL, hB, hV1, hV2, hb1, hb2, hH⟩
    set V := bigV C n m k V1 V2 H with hV
    have Vle : V ≤ coefK C * (n + m + 2) ^ degD C :=
      bigV_le C ⟨hL, hB, hV1, hV2, hb1, hb2, hH⟩ n2 an kn
    have input := input_enc es k fs
    -- first subroutine
    have sub3 : Sub P3 V1 (C.N1 * (n + 1))
        ([n, k, thetaOf n (fs.map val2).length, (fs.map val2).length] ++
          MinDegST.Enc.pairs (fs.map val2)) (K3 * n + K3)
        (fun out => ∃ ms, PmOf F k θ ms ∧ out = Z (molsL ms)) := by
      obtain ⟨wb, hw⟩ := h3 n G k F fs θ h.conn h.tree kn h.forest h.feas h.fls θ1 θn
      have e1 : Z ([n, k, thetaOf n (fs.map val2).length, (fs.map val2).length] ++
          MinDegST.Enc.pairs (fs.map val2)) = encThetaInput n k θ fs := by
        unfold encThetaInput
        rw [pairs_enc, fsl]
        simp [Z, hθ]
      refine ⟨det3, ?_, ?_, ?_, ?_⟩
      · rw [hV1, cs1]; omega
      · intro t j
        rw [e1]
        have := size_bd (wb t j)
        have e2 : 2 * (n + 2) = 2 * n + 4 := by ring
        rw [e2] at this
        rw [hV1, cw1]
        exact le_trans this (Nat.le_add_right _ _)
      · rw [e1]
        obtain ⟨t, a, b, lM, nd, eo, dec⟩ := hw
        exact ⟨t, a, b, lM.map molT, ⟨lM, nd, rfl, dec⟩, by rw [eo, mols_enc]⟩
      · rw [cN1]
        push_cast
        have := Nat.le_ceil K3
        have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        nlinarith
    -- second subroutine
    have sub6 : ∀ ms, PmOf F k θ ms → Sub P6 V2 (T2 C n (es.map val2).length)
        (inp n k (es.map val2) (fs.map val2) ++ molsL ms)
        (K6 * es.length * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6)
        (fun out => ∃ rg, QrOf G F k ms rg ∧ out = Z (famEnc rg)) := by
      rintro ms ⟨lM, nd, rfl, dec⟩
      obtain ⟨wb, hw⟩ := h6 n G es k F fs lM h.conn h.els h.tree kn h.forest h.feas h.fls nd dec.1
      have e1 : Z (inp n k (es.map val2) (fs.map val2) ++ molsL (lM.map molT)) =
          encDecompInput n es k fs lM := by
        unfold encDecompInput
        rw [input, mols_enc]
        simp [Z]
      refine ⟨det6, ?_, ?_, ?_, ?_⟩
      · rw [hV2, cs2]; omega
      · intro t j
        rw [e1]
        have := size_bd (wb t j)
        have e2 : 2 * (n + es.length + 2) = 2 * (n + m) + 4 := by rw [hm]; ring
        rw [e2] at this
        rw [hV2, cw2]
        exact le_trans this (Nat.le_add_right _ _)
      · rw [e1]
        obtain ⟨t, a, b, R, ⟨l𝓡, rnd, rfam, rset, eo⟩, regs⟩ := hw
        refine ⟨t, a, b, l𝓡.map (fun S => S.map Fin.val),
          ⟨l𝓡, rfl, rnd, rfam, fun lM' e' => ?_⟩, by rw [eo, fam_enc]⟩
        have : lM = lM' := (List.map_injective_iff.2 molT_inj) e'
        rw [← this, rset]; exact regs
      · unfold T2
        rw [cN2, ce, esl]
        push_cast
        have c6 := Nat.le_ceil K6
        have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have l0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg one_lt_two (by linarith)
        have l1 : Real.logb 2 ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
          have h2 : (n : ℝ) + 2 ≤ (2 : ℝ) ^ ((n : ℝ) + 2) := by
            have : n + 2 ≤ 2 ^ (n + 2) := (Nat.lt_two_pow_self).le
            have e : ((n : ℝ) + 2) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
            rw [e, Real.rpow_natCast]
            exact_mod_cast this
          have := Real.logb_le_logb_of_le one_lt_two (by linarith : (0 : ℝ) < (n : ℝ) + 2) h2
          rwa [Real.logb_rpow two_pos (by norm_num)] at this
        have l2 := pow_le_pow_left₀ l0 l1 e
        have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have : K6 * (m : ℝ) * (Real.logb 2 ((n : ℝ) + 2)) ^ e ≤
            (⌈K6⌉₊ : ℝ) * ((m : ℝ) + 1) * ((n : ℝ) + 2) ^ e := by
          refine mul_le_mul (mul_le_mul c6 (by linarith) m0 (Nat.cast_nonneg _)) l2
            (pow_nonneg l0 _) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        rw [← hm]
        linarith
    -- the program
    have s3' : CallSpec C.c3 P3.length V1 (C.N1 * (n + 1))
        ([n, k, thetaOf n (fs.map val2).length, (fs.map val2).length] ++
          MinDegST.Enc.pairs (fs.map val2)) ⌊K3 * n + K3⌋₊
        (fun out => ∃ ms, PmOf F k θ ms ∧ out = Z (molsL ms)) := by
      rw [cP3]; exact callSpec_of sub3
    have s6' : ∀ ms, PmOf F k θ ms → CallSpec C.c6 P6.length V2 (T2 C n (es.map val2).length)
        (inp n k (es.map val2) (fs.map val2) ++ molsL ms)
        ⌊K6 * es.length * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6⌋₊
        (fun out => ∃ rg, QrOf G F k ms rg ∧ out = Z (famEnc rg)) := by
      intro ms hms
      rw [cP6]; exact callSpec_of (sub6 ms hms)
    have inpl : (inp n k (es.map val2) (fs.map val2)).length = L := by
      simp [inp, pairs_len, hL, hm]; omega
    have z0 : (initState (encForestInput n es k fs)).reg 0 = (L : ℤ) := by
      rw [input]; simp [initState, inpl]
    have zi : ∀ i (h : i < (inp n k (es.map val2) (fs.map val2)).length),
        (initState (encForestInput n es k fs)).reg (i + 1) =
          (((inp n k (es.map val2) (fs.map val2))[i] : ℕ) : ℤ) := by
      intro i hi
      rw [input]; simp [initState, hi]
    have zz : ∀ y, L < y → (initState (encForestInput n es k fs)).reg y = 0 := by
      intro y hy
      rw [input]
      obtain ⟨j, rfl⟩ : ∃ j, y = j + 1 := ⟨y - 1, by omega⟩
      simp [initState, List.getD_eq_default,
        show (inp n k (es.map val2) (fs.map val2)).length ≤ j by omega]
    have spec := MinDegST.Chains.main_spec C (len3 := P3.length) (len6 := P6.length) (V := V)
      (n := n) (k := k) (es := es.map val2)
      (fs := fs.map val2) (Pm := PmOf F k θ) (Qr := QrOf G F k) sizes (by omega) kn
      (by rw [fsl]; exact an) (by rw [esl]; exact nm)
      (fun x hx => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
        exact ⟨p.1.isLt, p.2.isLt⟩)
      (fun x hx => by
        obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
        exact ⟨p.1.isLt, p.2.isLt⟩)
      s3' s6' (fun ms rg a b => wf_of h (by omega) an.le a b) (by rw [esl]) z0 zi zz
    obtain ⟨t, σ', exec, hcost, ms, rg, reg, pc, ent, po, T, ord, hPm, hQr, cout, outl, houtl,
      o0, ocells⟩ := spec
    have hout : outputRegs σ' =
        Z (molsL ms ++ famEnc rg ++ chainsOut ⟨n, k, es.map val2, fs.map val2, ms, rg⟩ reg ent T ord) := by
      rw [← houtl]
      refine outputRegs_eq (by rw [o0]; simp) (fun i hi => ?_)
      rw [List.getElem_map]
      exact ocells i (by simpa using hi)
    have bnd : Bounded V (initState (encForestInput n es k fs)).reg := by
      have valb : ∀ x ∈ inp n k (es.map val2) (fs.map val2), x ≤ n + m + k := by
        intro x hx
        unfold inp MinDegST.Enc.pairs at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.length_map] at hx
        rcases hx with (((a | a) | ⟨p, hp, a⟩) | a | a) | ⟨p, hp, a⟩
        · omega
        · omega
        · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
          have h1 := q.1.isLt
          have h2 := q.2.isLt
          simp only [val2] at a
          omega
        · omega
        · omega
        · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
          have h1 := q.1.isLt
          have h2 := q.2.isLt
          simp only [val2] at a
          omega
      have big : 4 * H + 1000 * (n + m) + k ≤ V := by rw [hV]; unfold bigV; omega
      have len : (inp n k (es.map val2) (fs.map val2)).length = L := by
        simp [inp, pairs_len, hL, hm]; omega
      have len : (inp n k (es.map val2) (fs.map val2)).length = L := inpl
      rw [input]
      refine bounded_init _ (by simp [len]; omega) (fun z hz => ?_)
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hz
      have := valb v hv
      simp only [Int.natAbs_natCast]; omega
    obtain ⟨halted, cost, regs, words⟩ := program_correct bnd exec
    refine ⟨t, halted, ?_, ?_, ?_⟩
    · rw [cost]
      have h3 : ((⌊K3 * n + K3⌋₊ : ℕ) : ℝ) ≤ K3 * n + K3 :=
        Nat.floor_le (add_nonneg (mul_nonneg K3pos.le (Nat.cast_nonneg _)) K3pos.le)
      have h6' : ((⌊K6 * es.length * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6⌋₊ : ℕ) : ℝ) ≤
          K6 * es.length * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6 := by
        have l0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) :=
          Real.logb_nonneg one_lt_two (by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
            linarith)
        exact Nat.floor_le (add_nonneg (mul_nonneg (mul_nonneg K6pos.le (Nat.cast_nonneg _))
          (pow_nonneg l0 _)) K6pos.le)
      have hc' : (t : ℝ) ≤ (4 * (P3.length : ℝ) + 48) * ((⌊K3 * n + K3⌋₊ : ℕ) + 1) +
          (4 * (P6.length : ℝ) + 48) *
            ((⌊K6 * es.length * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6⌋₊ : ℕ) + 1) +
          ((5000 * (n + m) + w1 + w2 + e + 5000 : ℕ) : ℝ) := by
        rw [cw1, cw2, ce, esl] at hcost
        exact_mod_cast hcost
      refine le_trans hc' (add_le_add (add_le_add ?_ ?_) le_rfl)
      · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · intro t' j
      exact size_poly (le_trans (words t' j) Vle)
    obtain ⟨lM, mnd, ems, dec⟩ := hPm
    obtain ⟨l𝓡, erg, rnd, rfam, regsR⟩ := hQr
    have hR := regsR lM ems
    set θc := ⌈(10 * n : ℝ) / (numComponents F : ℝ)⌉₊ with hθc
    have decc : IsThetaDecomp F k θc lM.toFinset := by
      have e : θc = (10 * n + (n - fs.length) - 1) / (n - fs.length) := by
        rw [hθc, theta_eq _ (by omega), fe]
      have θmin : θ = min θc n := by rw [hθ, e]; rfl
      by_cases c : θc ≤ n
      · rw [θmin, Nat.min_eq_left c] at dec; exact dec
      · rw [θmin, Nat.min_eq_right (by omega)] at dec
        exact theta_up F k θc (by omega) _ dec
    have θc1 : 1 ≤ θc := by
      refine Nat.ceil_pos.2 (div_pos ?_ ?_)
      · have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        linarith
      · exact_mod_cast (by omega : 0 < numComponents F)
    obtain ⟨φ, flow, value⟩ := h9 n G k F lM.toFinset (l𝓡.map List.toFinset).toFinset h.conn
      h.tree h.forest h.feas h.two decc hR
    have fpos : (0 : ℝ) < numComponents F := by exact_mod_cast (by omega : 0 < numComponents F)
    have hms : encMolecules lM = (ms.length :: triples ms).map (fun x : ℕ => (x : ℤ)) := by
      rw [ems]; exact mols_enc lM
    rw [erg] at cout
    obtain ⟨lA, eA, And, aug, len⟩ := MinDegST.Chains.half_flow_augmenting_chains h.conn h.els h.tree h.forest
      h.feas h.fls mnd dec.1 rnd rfam hR hms cout θc1 (by omega) φ flow
      (c9 * numComponents F) (mul_pos c9pos fpos) value
    refine ⟨lM, l𝓡, lA, ?_, mnd, decc, rnd, rfam, hR, And, aug, ?_⟩
    · have : outputOf (run (RAM.program (MinDegST.L161.main C)) noOracle noCoins
          (encForestInput n es k fs) t) = outputRegs σ' := by
        unfold outputOf outputRegs
        rw [regs]
      rw [this, hout, mols_enc, fam_enc, eA, ← ems, erg]
      simp [Z]; rfl
    · linarith
  refine ⟨RAM.program (MinDegST.L161.main C), width, c9 / 2, deterministic_program _,
    by positivity, ?_, ?_⟩
  · intro n G es k F fs a b c d e' f g i
    obtain ⟨_, _, _, w, _⟩ := key n G es k F fs ⟨a, b, c, d, e', f, g, i⟩
    exact w
  intro ε hε
  obtain ⟨M, Mpos, hM⟩ := log_bd ε hε e
  set A3 : ℝ := 4 * P3.length + 48 with hA3
  set A6 : ℝ := 4 * P6.length + 48 with hA6
  have A3p : 0 < A3 := by positivity
  have A6p : 0 < A6 := by positivity
  set K := A3 * (3 * K3 + 1) + A6 * (K6 * M + K6 + 1) + 15000 + ((w1 + w2 + e + 5000 : ℕ) : ℝ)
    with hK
  have Kpos : 0 < K := by positivity
  refine ⟨K, Kpos, fun n G es k F fs a b c d e' f g i => ?_⟩
  obtain ⟨t, halted, cost, _, out⟩ := key n G es k F fs ⟨a, b, c, d, e', f, g, i⟩
  refine ⟨t, halted, le_trans cost ?_, out⟩
  have count := forest_list F e'.2 g
  have n2 : 2 ≤ n := by omega
  have nm : n ≤ es.length + 1 := by
    obtain ⟨T, Tle, Ttree⟩ := a.exists_isTree_le
    have c1 := forest_count T Ttree.IsAcyclic
    have one : numComponents T = 1 := by
      unfold numComponents
      have := Ttree.isConnected.nonempty
      have : Subsingleton T.ConnectedComponent :=
        Ttree.isConnected.preconnected.subsingleton_connectedComponent
      have : Nonempty T.ConnectedComponent := ⟨T.connectedComponentMk (Classical.arbitrary _)⟩
      exact Nat.card_of_subsingleton (Classical.arbitrary T.ConnectedComponent)
    have le : T.edgeSet.ncard ≤ es.length := by
      have sub : T.edgeSet ⊆ ((es.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin n))) := by
        intro x hx
        rw [Finset.mem_coe, List.mem_toFinset]
        exact b.2.2 x (SimpleGraph.edgeSet_mono Tle hx)
      refine le_trans (Set.ncard_le_ncard sub (Finset.finite_toSet _)) ?_
      rw [Set.ncard_coe_finset]
      exact le_trans (List.toFinset_card_le _) (by simp)
    omega
  set m := es.length with hm
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have nr : (2 : ℝ) ≤ n := by exact_mod_cast n2
  have n2m : (n : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : n ≤ 2 * m)
  set p := (n : ℝ) ^ ε with hp
  have p1 : 1 ≤ p := Real.one_le_rpow (by linarith) hε.le
  set q := (m : ℝ) * p with hq
  have q1 : 1 ≤ q := one_le_mul_of_one_le_of_one_le m1 p1
  have mq : (m : ℝ) ≤ q := le_mul_of_one_le_right (by linarith) p1
  have nq : (n : ℝ) ≤ 2 * q := by linarith
  have lg := hM n n2
  have l0 : 0 ≤ Real.logb 2 ((n : ℝ) + 2) := Real.logb_nonneg one_lt_two (by linarith)
  have t3 : A3 * (K3 * n + K3 + 1) ≤ A3 * (3 * K3 + 1) * q := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ A3p.le
    have h1 := mul_le_mul_of_nonneg_left nq K3pos.le
    have h2 := mul_le_mul_of_nonneg_left q1 K3pos.le
    nlinarith
  have t6 : A6 * (K6 * m * (Real.logb 2 ((n : ℝ) + 2)) ^ e + K6 + 1) ≤
      A6 * (K6 * M + K6 + 1) * q := by
    rw [mul_assoc A6 (K6 * M + K6 + 1) q]
    refine mul_le_mul_of_nonneg_left ?_ A6p.le
    have h1 : K6 * m * (Real.logb 2 ((n : ℝ) + 2)) ^ e ≤ K6 * M * q := by
      have := mul_le_mul_of_nonneg_left lg (mul_nonneg K6pos.le (Nat.cast_nonneg m))
      refine le_trans this (le_of_eq ?_)
      rw [hq]; ring
    have h2 := mul_le_mul_of_nonneg_left q1 K6pos.le
    nlinarith
  have rest : ((5000 * (n + m) + w1 + w2 + e + 5000 : ℕ) : ℝ) ≤
      (15000 + ((w1 + w2 + e + 5000 : ℕ) : ℝ)) * q := by
    have h1 : ((w1 + w2 + e + 5000 : ℕ) : ℝ) ≤ ((w1 + w2 + e + 5000 : ℕ) : ℝ) * q :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) q1
    push_cast at h1 ⊢
    nlinarith
  have total : K * q = A3 * (3 * K3 + 1) * q + A6 * (K6 * M + K6 + 1) * q +
      (15000 + ((w1 + w2 + e + 5000 : ℕ) : ℝ)) * q := by rw [hK]; ring
  have final : K * (m : ℝ) * p = K * q := by rw [hq]; ring
  rw [final]
  linarith

end MinDegST.AddOne
end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_16_1 := @MinDegST.AddOne.chk_lemma_16_1
