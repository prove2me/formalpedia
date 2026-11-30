-- Prove2me | solution 1 for BlocksBias.optimal_absolute_bias_for_disjoint_even_relations
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:32:32.373878+00:00
-- url     : https://prove2.me/submissions/a1663aab-b93b-4be5-a8cf-754d82fa0bc6

import Definitions.hex_ea.hex_44.Def_B66P0504
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open BlocksBias
private def fib {q k : ℕ} {r : Fin k → ℕ} : Atom q r → Finset (Point q r)
  | .inl j => {.inl j}
  | .inr p => {.inr (p,false),.inr (p,true)}
private theorem fibers {q k : ℕ} {r : Fin k → ℕ} (a : Atom q r) : (fib a).Nonempty ∧ admissible (fib a) := by
  classical
  cases a with
  | inl a =>
    refine ⟨⟨_,Finset.mem_singleton_self _⟩,fun i => ?_⟩
    rw [Finset.filter_eq_empty_iff.mpr (by intro x hx; obtain rfl := Finset.mem_singleton.mp hx; simp [group])]
    exact ⟨0,rfl⟩
  | inr p =>
    refine ⟨⟨_,Finset.mem_insert_self _ _⟩,fun i => ?_⟩
    have g (x : Point q r) (hx : x∈fib (Sum.inr p)) : group x=some p.1 := by
      rcases Finset.mem_insert.mp hx with e|e
      · subst x; rfl
      · obtain rfl := Finset.mem_singleton.mp e; rfl
    by_cases h : p.1=i
    · rw [Finset.filter_eq_self.mpr (fun x hx => (g x hx).trans (congrArg some h))]; simp [fib]
    · rw [Finset.filter_eq_empty_iff.mpr (fun x hx e => h (Option.some.inj ((g x hx).symm.trans e)))]; exact ⟨0,rfl⟩
private theorem fmem {q k : ℕ} {r : Fin k → ℕ} (x : Point q r) (a : Atom q r) : x∈fib a ↔ atom x=a := by
  cases x with
  | inl x => cases a <;> simp [fib,atom]
  | inr x => obtain ⟨x,b⟩ := x; cases a <;> cases b <;> simp [fib,atom]
private theorem denom {q k : ℕ} (r : Fin k → ℕ) : Fintype.card (Atom q r)=capacity q r := by simp [Atom,capacity,Fintype.card_sigma]
private theorem proper {q k : ℕ} {r : Fin k → ℕ} (hc : 2≤capacity q r) (a : Atom q r) : (fib a)ᶜ.Nonempty := by
  classical
  have neq : ∃ b : Atom q r, b≠a := by
    by_contra! all; have eq : (Finset.univ : Finset (Atom q r))={a} := by ext j; simp [all j]
    have h := congrArg Finset.card eq; simp only [Finset.card_univ,denom,Finset.card_singleton] at h; omega
  obtain ⟨b,hn⟩ := neq; obtain ⟨x,hx⟩ := (fibers b).1
  exact ⟨x,Finset.mem_compl.mpr (fun ha => hn (((fmem _ _).1 hx).symm.trans ((fmem _ _).1 ha)))⟩
private theorem groupEven {q k : ℕ} (r : Fin k → ℕ) (i : Fin k) :
    Even ((Finset.univ.filter fun x : Point q r => group x=some i).card) := by
  classical
  let f := fun p : Fin (r i) × Bool => (Sum.inr (⟨i,p.1⟩,p.2) : Point q r)
  have inj : Function.Injective f := by rintro ⟨x,b⟩ ⟨y,c⟩ h; simpa [f] using h
  have eq : Finset.univ.image f = (Finset.univ.filter fun x : Point q r => group x=some i) := by
    ext x; rw [Finset.mem_filter]; simp only [Finset.mem_univ,true_and]; cases x with
    | inl a => simp [f,group]
    | inr x => obtain ⟨⟨j,t⟩,b⟩ := x; by_cases h : j=i
               · subst j; exact ⟨fun _ => rfl,fun _ => Finset.mem_image.mpr ⟨(t,b),Finset.mem_univ _,rfl⟩⟩
               · simp [f,group,h,Ne.symm h]
  rw [←eq,Finset.card_image_of_injective _ inj]; simp
private theorem complement {q k : ℕ} {r : Fin k → ℕ} {s : Finset (Point q r)} (hs : admissible s) : admissible sᶜ := by
  classical
  intro i; let g := (Finset.univ.filter fun x : Point q r => group x=some i)
  have all := groupEven (q:=q) r i
  have part := Finset.card_filter_add_card_filter_not (s:=g) (fun x => x∈s)
  have a : g.filter (fun x => x∈s) = s.filter (fun x => group x=some i) := by ext; simp [g,and_comm]
  have b : g.filter (fun x => x∉s) = sᶜ.filter (fun x => group x=some i) := by ext; simp [g,and_comm]
  rw [a,b] at part; obtain ⟨u,hu⟩ := hs i; obtain ⟨v,hv⟩ := all; change g.card = _ at hv
  exact ⟨v-u,by omega⟩
private theorem units {q k : ℕ} {r : Fin k → ℕ} {s : Finset (Point q r)} (hn : s.Nonempty) (hs : admissible s) :
    2 ≤ ∑ x ∈ s, value x := by
  classical
  have bound : s.card≤∑ x ∈ s,value x := by
    calc
      _ = ∑ _x ∈ s, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun x _ => by cases x <;> simp [value]
  by_cases hc : 2≤s.card
  · exact hc.trans bound
  · have card1 : s.card=1 := by have := Finset.card_pos.mpr hn; omega
    obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp card1
    cases x with
    | inl x => simp [value]
    | inr p =>
      have h := hs p.1.1
      rw [Finset.filter_eq_self.mpr (by intro x hx; obtain rfl := Finset.mem_singleton.mp hx; rfl),Finset.card_singleton] at h
      exact (Nat.not_even_one h).elim
private theorem sum_by_fiber {q k : ℕ} {r : Fin k → ℕ} (w : Point q r → ℝ) :
    (∑ a : Atom q r, ∑ x ∈ fib a,w x)=∑ x,w x := by
  classical
  have inner (a : Atom q r) : (∑ x ∈ fib a,w x) = ∑ x : Point q r, if atom x=a then w x else 0 := by
    have h : Finset.univ.filter (fun x : Point q r => atom x=a)=fib a := by ext x; simp [fmem]
    rw [←Finset.sum_filter,h]
  simp_rw [inner]; rw [Finset.sum_comm]; simp
private theorem normUnits {q k : ℕ} {r : Fin k → ℕ} : (∑ x : Point q r,(value x:ℝ))=2*capacity q r := by
  rw [←sum_by_fiber]; have mass (a : Atom q r) : (∑ x ∈ fib a,(value x:ℝ))=2 := by cases a <;> norm_num [fib,value]
  simp_rw [mass]; simp [capacity,mul_comm]

private theorem labels (q k : ℕ) (r : Fin k → ℕ) (s : Finset (Point q r)) : descends s ↔ admissible s := by
  classical
  let p : V q r →ₗ[ZMod 2] ZMod 2 := {
    toFun := fun v => ∑ x ∈ s,v x
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] }
  have coeff (i : Fin k) : p (relation q r i) = ((s.filter fun x => group x=some i).card:ZMod 2) :=
    Finset.sum_boole _ _
  constructor
  · rintro ⟨f,h⟩ i
    have mem : relation q r i∈relations q r := Submodule.subset_span ⟨i,rfl⟩
    have zero : (relations q r).mkQ (relation q r i)=0 := by
      change relation q r i∈LinearMap.ker _; rwa [Submodule.ker_mkQ]
    apply ZMod.natCast_eq_zero_iff_even.mp
    rw [←coeff]; exact (h (relation q r i)).symm.trans (by rw [zero,map_zero])
  · intro even
    have kill : relations q r ≤ LinearMap.ker p := by
      apply Submodule.span_le.mpr; rintro v ⟨i,rfl⟩
      exact (coeff i).trans (ZMod.natCast_eq_zero_iff_even.mpr (even i))
    exact ⟨(relations q r).liftQ p kill,fun _ => rfl⟩

theorem solution (q k : ℕ) (r : Fin k → ℕ) (hc : 2≤BlocksBias.capacity q r) :
    (∀ s : Finset (BlocksBias.Point q r), BlocksBias.descends s ↔ BlocksBias.admissible s) ∧
      IsLeast {E : ℝ | BlocksBias.risk (q:=q) r E} (1-2/(BlocksBias.capacity q r:ℝ)) := by
  refine ⟨labels q k r,?_⟩
  classical
  let n := (capacity q r:ℝ); have pos : 0<n := by dsimp only [n]; exact_mod_cast (show 0<capacity q r by omega)
  let w := fun x : Point q r => (value x:ℝ)/(2*n)
  have wsum : (∑ x,w x)=1 := by dsimp only [w]; simp_rw [div_eq_mul_inv,←Finset.sum_mul,normUnits]; exact mul_inv_cancel₀ (by positivity : 2*n≠0)
  have wm {s : Finset (Point q r)} (hn : s.Nonempty) (hs : admissible s) : 1/n≤∑ x ∈ s,w x := by
    dsimp only [w]; simp_rw [div_eq_mul_inv,←Finset.sum_mul]; rw [←div_eq_mul_inv,←div_eq_mul_inv,div_le_div_iff₀ pos (by positivity)]; have h : (2:ℝ) ≤ ∑ x ∈ s,(value x:ℝ) := by exact_mod_cast units hn hs
    nlinarith [mul_le_mul_of_nonneg_right h pos.le]
  refine ⟨⟨w,fun x => div_nonneg (Nat.cast_nonneg _) (by positivity),wsum,?_⟩,?_⟩
  · intro s hs ht ok; have lo := wm hs ok; have hi := wm ht (complement ok)
    have sum := Finset.sum_add_sum_compl s w; rw [wsum] at sum
    apply abs_le.mpr; change -(1-2/n)≤_ ∧ _≤1-2/n; simp only [div_eq_mul_inv,one_mul] at lo hi ⊢; constructor <;> linarith
  · rintro E ⟨p,_,hp,err⟩
    have bound (a : Atom q r) : 1-E≤2*∑ x ∈ fib a,p x := by
      have h := (le_abs_self _).trans (err (fib a) (fibers a).1 (proper hc a) (fibers a).2); linarith
    have tot := Finset.sum_le_sum (s:=Finset.univ) (fun a _ => bound a)
    simp only [Finset.sum_const,Finset.card_univ,denom,nsmul_eq_mul,←Finset.mul_sum,sum_by_fiber,hp,mul_one] at tot
    change 1-2/n≤E; have h : 1-E≤2/n := (le_div_iff₀ pos).mpr (by dsimp [n]; linarith [tot]); linarith
