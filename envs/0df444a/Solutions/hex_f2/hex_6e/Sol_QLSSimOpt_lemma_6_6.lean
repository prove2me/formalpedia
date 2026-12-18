-- Prove2me | solution 1 for QLSSimOpt.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:40:06.265354+00:00
-- url     : https://prove2.me/submissions/0c5cbd06-6a73-4598-8a8a-175ae5d3d5a2

import Mathlib
import Definitions.hex_33.hex_15.Def_QLSSimOpt_History

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

open QLSSimOpt

namespace L66

section poly
variable {m : ℕ}

/-- The monomial `∏_{i ∈ S} z_i` on `{0,1}^m`. -/
def mono (S : Finset (Fin m)) : (Fin m → Bool) → ℂ := fun z => if ∀ i ∈ S, z i = true then 1 else 0

/-- Functions of degree at most `k`. -/
def LD (m k : ℕ) : Submodule ℂ ((Fin m → Bool) → ℂ) :=
  Submodule.span ℂ {f | ∃ S : Finset (Fin m), S.card ≤ k ∧ f = mono S}

lemma mono_mem {k : ℕ} (S : Finset (Fin m)) (hS : S.card ≤ k) : mono S ∈ LD m k :=
  Submodule.subset_span ⟨S, hS, rfl⟩

lemma LD_mono {k k' : ℕ} (h : k ≤ k') : LD m k ≤ LD m k' := by
  apply Submodule.span_mono
  rintro f ⟨S, hS, rfl⟩
  exact ⟨S, hS.trans h, rfl⟩

lemma mono_mul (S T : Finset (Fin m)) : mono S * mono T = mono (S ∪ T) := by
  funext z
  simp only [Pi.mul_apply, mono, Finset.mem_union]
  by_cases h1 : ∀ i ∈ S, z i = true
  · by_cases h2 : ∀ i ∈ T, z i = true
    · rw [if_pos h1, if_pos h2, if_pos (fun i hi => hi.elim (h1 i) (h2 i)), one_mul]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (fun i hi => h i (Or.inr hi))), mul_zero]
  · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (fun i hi => h i (Or.inl hi)))]

lemma LD_mul {a b : ℕ} {f g : (Fin m → Bool) → ℂ} (hf : f ∈ LD m a) (hg : g ∈ LD m b) :
    f * g ∈ LD m (a + b) := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    obtain ⟨S, hS, rfl⟩ := hf'
    induction hg using Submodule.span_induction with
    | mem g hg' =>
      obtain ⟨T, hT, rfl⟩ := hg'
      rw [mono_mul]
      apply mono_mem
      exact (Finset.card_union_le S T).trans (Nat.add_le_add hS hT)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma LD_const (k : ℕ) (c : ℂ) : (fun _ => c : (Fin m → Bool) → ℂ) ∈ LD m k := by
  have : (fun _ => c : (Fin m → Bool) → ℂ) = c • mono ∅ := by
    funext z; simp [mono]
  rw [this]
  exact Submodule.smul_mem _ c (mono_mem ∅ (by simp))

lemma LD_var (i : Fin m) : (fun z : Fin m → Bool => if z i = true then (1 : ℂ) else 0) ∈ LD m 1 := by
  have : (fun z : Fin m → Bool => if z i = true then (1 : ℂ) else 0) = mono {i} := by
    funext z; simp [mono]
  rw [this]
  exact mono_mem {i} (by simp)

lemma LD_star {k : ℕ} {f : (Fin m → Bool) → ℂ} (hf : f ∈ LD m k) :
    (fun z => star (f z)) ∈ LD m k := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    obtain ⟨S, hS, rfl⟩ := hf'
    have : (fun z => star (mono S z)) = mono S := by
      funext z; simp only [mono]; split_ifs <;> simp
    rw [this]; exact mono_mem S hS
  | zero => simp only [Pi.zero_apply, star_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have : (fun z => star ((x + y) z)) = (fun z => star (x z)) + (fun z => star (y z)) := by
      funext z; simp
    rw [this]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have : (fun z => star ((c • x) z)) = star c • (fun z => star (x z)) := by
      funext z; simp [mul_comm]
    rw [this]; exact Submodule.smul_mem _ _ hx

lemma LD_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin m → Bool) → ℂ)
    (hf : ∀ i ∈ s, f i ∈ LD m k) : (fun z => ∑ i ∈ s, f i z) ∈ LD m k := by
  have : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by
    funext z; simp
  rw [this]
  exact Submodule.sum_mem _ hf

/-- The sign `(-1)^{|z|}`. -/
def sgn (z : Fin m → Bool) : ℂ := ∏ i, if z i = true then -1 else 1

/-- Flipping the bit `j`. -/
def flip (j : Fin m) : (Fin m → Bool) ≃ (Fin m → Bool) where
  toFun z := Function.update z j (!z j)
  invFun z := Function.update z j (!z j)
  left_inv z := by
    funext i; by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]
  right_inv z := by
    funext i; by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h]

lemma sgn_flip (j : Fin m) (z : Fin m → Bool) : sgn (flip j z) = - sgn z := by
  unfold sgn
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => if z i = true then (-1 : ℂ) else 1) (Finset.mem_univ j)]
  have h1 : ∀ i ∈ Finset.univ.erase j, (if (flip j z) i = true then (-1 : ℂ) else 1) =
      if z i = true then -1 else 1 := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    simp [flip, Function.update_of_ne hij]
  rw [Finset.prod_congr rfl h1]
  simp only [flip, Equiv.coe_fn_mk, Function.update_self]
  cases z j <;> simp

lemma sum_sgn_LD {k : ℕ} (hk : k < m) {f : (Fin m → Bool) → ℂ} (hf : f ∈ LD m k) :
    ∑ z, sgn z * f z = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf' =>
    obtain ⟨S, hS, rfl⟩ := hf'
    have : ∃ j, j ∉ S := by
      by_contra h
      push_neg at h
      have : S = Finset.univ := Finset.eq_univ_of_forall h
      rw [this, Finset.card_univ, Fintype.card_fin] at hS
      omega
    obtain ⟨j, hj⟩ := this
    have hmono : ∀ z, mono S (flip j z) = mono S z := by
      intro z
      simp only [mono]
      have : ∀ i ∈ S, (flip j z) i = z i := by
        intro i hi
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp [flip, Function.update_of_ne hij]
      by_cases h : ∀ i ∈ S, z i = true
      · rw [if_pos h, if_pos (fun i hi => (this i hi).trans (h i hi))]
      · rw [if_neg h, if_neg (fun h' => h (fun i hi => (this i hi).symm.trans (h' i hi)))]
    have h2 : ∑ z, sgn z * mono S z = ∑ z, sgn (flip j z) * mono S (flip j z) :=
      (Equiv.sum_comp (flip j) (fun z => sgn z * mono S z)).symm
    simp only [sgn_flip, hmono, neg_mul, Finset.sum_neg_distrib] at h2
    linear_combination h2 / 2
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul c x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ z, sgn z * (c * x z) = c * ∑ z, sgn z * x z by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z _; ring, hx, mul_zero]

end poly

section instr
variable {m : ℕ}

lemma bitOracle_LD (u u' : Qubits (Nat.clog 2 m + 1)) :
    (fun z => bitOracle m z u u') ∈ LD m 1 := by
  simp only [bitOracle, Matrix.of_apply, bitFlipMap]
  by_cases h : bitsToNat (fun j : Fin (Nat.clog 2 m) => u' (Fin.castSucc j)) < m
  · simp only [dif_pos h]
    set j : Fin m := ⟨_, h⟩
    set c0 : ℂ := if u = Function.update u' (Fin.last _) (xor (u' (Fin.last _)) false) then 1 else 0
    set c1 : ℂ := if u = Function.update u' (Fin.last _) (xor (u' (Fin.last _)) true) then 1 else 0
    have : (fun z : Fin m → Bool =>
        if u = Function.update u' (Fin.last _) (xor (u' (Fin.last _)) (z j)) then (1 : ℂ) else 0) =
        (fun _ => c0) + (c1 - c0) • (fun z : Fin m → Bool => if z j = true then (1 : ℂ) else 0) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      cases hz : z j
      · simp [c0]
      · simp [c1]
    rw [this]
    exact Submodule.add_mem _ (LD_const 1 c0) (Submodule.smul_mem _ _ (LD_var j))
  · simp only [dif_neg h]
    exact LD_const 1 _

lemma applyOn_LD {N k a : ℕ} (w : Fin k ↪ Fin N) (V : (Fin m → Bool) → Matrix (Qubits k) (Qubits k) ℂ)
    (hV : ∀ u u', (fun z => V z u u') ∈ LD m a) (x x' : Qubits N) :
    (fun z => applyOn w (V z) x x') ∈ LD m a := by
  by_cases hP : ∀ i, i ∉ Set.range w → x i = x' i
  · have : (fun z => applyOn w (V z) x x') = fun z => V z (x ∘ w) (x' ∘ w) := by
      funext z; unfold applyOn; simp only [Matrix.of_apply]; rw [if_pos hP]
    rw [this]; exact hV _ _
  · have : (fun z => applyOn w (V z) x x') = fun _ => 0 := by
      funext z; unfold applyOn; simp only [Matrix.of_apply]; rw [if_neg hP]
    rw [this]; exact LD_const _ 0

lemma controlledOn_LD {N a : ℕ} (c : Fin N) (M : (Fin m → Bool) → Matrix (Qubits N) (Qubits N) ℂ)
    (hM : ∀ x x', (fun z => M z x x') ∈ LD m a) (x x' : Qubits N) :
    (fun z => controlledOn c (M z) x x') ∈ LD m a := by
  by_cases hc : x c = true
  · have : (fun z => controlledOn c (M z) x x') = fun z => M z x x' := by
      funext z; simp only [controlledOn, Matrix.of_apply, if_pos hc]
    rw [this]; exact hM _ _
  · have : (fun z => controlledOn c (M z) x x') = fun _ => (1 : Matrix (Qubits N) (Qubits N) ℂ) x x' := by
      funext z; simp only [controlledOn, Matrix.of_apply, if_neg hc]
    rw [this]; exact LD_const _ _

lemma instr_LD {N : ℕ} (i : Instr Unit (fun _ => Nat.clog 2 m + 1) N) (x x' : Qubits N) :
    (fun z => i.mat (bitOrc m z) x x') ∈ LD m (i.queryCount ()) := by
  cases i with
  | gate k hk w V hV =>
    simp only [Instr.mat, Instr.queryCount]
    exact LD_const _ _
  | query o adj ctrl w hc =>
    have hq : (Instr.query o adj ctrl w hc : Instr Unit (fun _ => Nat.clog 2 m + 1) N).queryCount () = 1 := by
      simp [Instr.queryCount]
    rw [hq]
    have hV : ∀ u u', (fun z => (if adj then (bitOrc m z o)ᴴ else bitOrc m z o) u u') ∈ LD m 1 := by
      intro u u'
      cases adj
      · simp only [Bool.false_eq_true, if_false, bitOrc]
        exact bitOracle_LD u u'
      · simp only [if_true, bitOrc, Matrix.conjTranspose_apply]
        exact LD_star (bitOracle_LD u' u)
    cases ctrl with
    | none =>
      simp only [Instr.mat]
      exact applyOn_LD w _ hV x x'
    | some c =>
      simp only [Instr.mat]
      exact controlledOn_LD c _ (applyOn_LD w _ hV) x x'

/-- Vector families with entries of degree at most `k`. -/
def VLD {N : ℕ} (k : ℕ) (ψ : (Fin m → Bool) → EuclideanSpace ℂ (Qubits N)) : Prop :=
  ∀ x, (fun z => ψ z x) ∈ LD m k

lemma act_VLD {N a b : ℕ} (M : (Fin m → Bool) → Matrix (Qubits N) (Qubits N) ℂ)
    (hM : ∀ x x', (fun z => M z x x') ∈ LD m a) (ψ : (Fin m → Bool) → EuclideanSpace ℂ (Qubits N))
    (hψ : VLD b ψ) : VLD (a + b) (fun z => act (M z) (ψ z)) := by
  intro x
  have : (fun z => act (M z) (ψ z) x) = fun z => ∑ y, M z x y * ψ z y := by
    funext z; simp [act, Matrix.mulVec, dotProduct]
  rw [this]
  apply LD_sum
  intro y _
  exact LD_mul (hM x y) (hψ y)

lemma wireProj_LD {N : ℕ} (w : Fin N) (v : Bool) (x x' : Qubits N) :
    (fun _ : Fin m → Bool => wireProj w v x x') ∈ LD m 0 := LD_const _ _

end instr

section runs
variable {m : ℕ}

lemma runs_struct {N : ℕ} (P : QProg Unit (fun _ => Nat.clog 2 m + 1) N 0) :
    ∀ (k : ℕ) (ψ : (Fin m → Bool) → EuclideanSpace ℂ (Qubits N)), VLD k ψ →
      ∃ L : List (Bool × ℕ × ((Fin m → Bool) → EuclideanSpace ℂ (Qubits N))),
        (∀ z, (P.runs (bitOrc m z) (ψ z)).map (fun r => (r.flag, r.queries (), r.state)) =
          L.map (fun e => (e.1, e.2.1, e.2.2 z))) ∧
        (∀ e ∈ L, VLD (k + e.2.1) e.2.2) := by
  induction P with
  | halt f out =>
    intro k ψ hψ
    refine ⟨[(f, 0, ψ)], ?_, ?_⟩
    · intro z; simp [QProg.runs]
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      simpa using hψ
  | step i k' ih =>
    intro k ψ hψ
    obtain ⟨L, hL1, hL2⟩ := ih (i.queryCount () + k) (fun z => act (i.mat (bitOrc m z)) (ψ z))
      (act_VLD _ (instr_LD i) ψ hψ)
    refine ⟨L.map (fun e => (e.1, i.queryCount () + e.2.1, e.2.2)), ?_, ?_⟩
    · intro z
      have h1 := congrArg (List.map (fun t : Bool × ℕ × EuclideanSpace ℂ (Qubits N) =>
        (t.1, i.queryCount () + t.2.1, t.2.2))) (hL1 z)
      simp only [List.map_map] at h1
      simp only [QProg.runs, List.map_map]
      exact h1
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have := hL2 e' he'
      have heq : i.queryCount () + k + e'.2.1 = k + (i.queryCount () + e'.2.1) := by ring
      rw [heq] at this
      exact this
  | measure w k0 k1 ih0 ih1 =>
    intro k ψ hψ
    have h0 := act_VLD (fun _ => wireProj w false) (fun x x' => wireProj_LD w false x x') ψ hψ
    have h1 := act_VLD (fun _ => wireProj w true) (fun x x' => wireProj_LD w true x x') ψ hψ
    rw [Nat.zero_add] at h0 h1
    obtain ⟨L0, hA0, hB0⟩ := ih0 k _ h0
    obtain ⟨L1, hA1, hB1⟩ := ih1 k _ h1
    refine ⟨L0 ++ L1, ?_, ?_⟩
    · intro z
      simp only [QProg.runs, List.map_append, List.map_append]
      rw [hA0 z, hA1 z]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hB0 e he
      · exact hB1 e he

end runs

section unit
variable {m : ℕ}

lemma bitFlipMap_invol (z : Fin m → Bool) (x : Qubits (Nat.clog 2 m + 1)) :
    bitFlipMap m z (bitFlipMap m z x) = x := by
  have key : ∀ v, bitsToNat (fun j : Fin (Nat.clog 2 m) =>
      (Function.update x (Fin.last _) v) (Fin.castSucc j)) =
      bitsToNat (fun j : Fin (Nat.clog 2 m) => x (Fin.castSucc j)) := by
    intro v; congr 1; funext j; exact Function.update_of_ne (Fin.castSucc_ne_last j) _ _
  unfold bitFlipMap
  by_cases h : bitsToNat (fun j : Fin (Nat.clog 2 m) => x (Fin.castSucc j)) < m
  · rw [dif_pos h, dif_pos (by rw [key]; exact h)]
    simp only [Function.update_self, Function.update_idem]
    have hz : z ⟨bitsToNat (fun j : Fin (Nat.clog 2 m) => (Function.update x (Fin.last _)
        (xor (x (Fin.last _)) (z ⟨_, h⟩))) (Fin.castSucc j)), by rw [key]; exact h⟩ = z ⟨_, h⟩ := by
      congr 1; exact Fin.ext (key _)
    rw [hz, Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_eq_self]
  · rw [dif_neg h, dif_neg h]

lemma bitOracle_unitary (z : Fin m → Bool) :
    bitOracle m z ∈ Matrix.unitaryGroup (Qubits (Nat.clog 2 m + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, bitOracle, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (bitFlipMap m z x)]
  · simp only [if_true, star_one, one_mul]
    by_cases hx : x = x'
    · subst hx; simp
    · rw [if_neg hx, if_neg]
      intro h
      apply hx
      rw [← bitFlipMap_invol z x, h, bitFlipMap_invol]
  · intro y _ hy
    rw [if_neg hy]; simp
  · simp

lemma sum_agree {N k : ℕ} (w : Fin k ↪ Fin N) (x : Qubits N) (g : Qubits k → ℂ) :
    ∑ y : Qubits N, (if ∀ i, i ∉ Set.range w → y i = x i then g (y ∘ w) else 0) = ∑ u, g u := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun y => y ∘ w) (fun u => Function.extend w u x)
  · intro y _; exact Finset.mem_univ _
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    apply Function.extend_apply'
    rintro ⟨a, rfl⟩
    exact hi ⟨a, rfl⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    funext i
    by_cases hi : ∃ a, w a = i
    · obtain ⟨a, rfl⟩ := hi
      exact w.injective.extend_apply _ _ a
    · rw [Function.extend_apply' _ _ _ hi, hy i (fun ⟨a, ha⟩ => hi ⟨a, ha⟩)]
  · intro u _
    funext a
    exact w.injective.extend_apply u x a
  · intro y _; rfl

lemma applyOn_unitary {N k : ℕ} (w : Fin k ↪ Fin N) (V : Matrix (Qubits k) (Qubits k) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits k) ℂ) :
    applyOn w V ∈ Matrix.unitaryGroup (Qubits N) ℂ := by
  classical
  have hVV : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  rw [Matrix.mul_apply]
  unfold applyOn
  simp only [Matrix.star_apply, Matrix.of_apply]
  by_cases hxx : ∀ i, i ∉ Set.range w → x i = x' i
  · have h1 : ∀ y : Qubits N, star (if ∀ i, i ∉ Set.range w → y i = x i then V (y ∘ w) (x ∘ w) else 0) *
        (if ∀ i, i ∉ Set.range w → y i = x' i then V (y ∘ w) (x' ∘ w) else 0) =
        if ∀ i, i ∉ Set.range w → y i = x i then star (V (y ∘ w) (x ∘ w)) * V (y ∘ w) (x' ∘ w) else 0 := by
      intro y
      by_cases hy : ∀ i, i ∉ Set.range w → y i = x i
      · rw [if_pos hy, if_pos hy, if_pos (fun i hi => (hy i hi).trans (hxx i hi))]
      · rw [if_neg hy, if_neg hy, star_zero, zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => h1 y), sum_agree w x
      (fun u => star (V u (x ∘ w)) * V u (x' ∘ w))]
    have h2 := congrFun (congrFun hVV (x ∘ w)) (x' ∘ w)
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.star_apply] at h2
    rw [h2, Matrix.one_apply, Matrix.one_apply]
    have hiff : x ∘ w = x' ∘ w ↔ x = x' := by
      constructor
      · intro h
        funext i
        by_cases hi : i ∈ Set.range w
        · obtain ⟨a, rfl⟩ := hi
          exact congrFun h a
        · exact hxx i hi
      · intro h; rw [h]
    by_cases h : x = x'
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · rw [Matrix.one_apply, if_neg (fun h => hxx (fun i _ => congrFun h i))]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : ∀ i, i ∉ Set.range w → y i = x i
    · by_cases hy' : ∀ i, i ∉ Set.range w → y i = x' i
      · exact absurd (fun i hi => (hy i hi).symm.trans (hy' i hi)) hxx
      · rw [if_neg hy', mul_zero]
    · rw [if_neg hy, star_zero, zero_mul]

lemma controlledOn_unitary {N : ℕ} (c : Fin N) (M : Matrix (Qubits N) (Qubits N) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Qubits N) ℂ) (hMc : ∀ x x', x c ≠ x' c → M x x' = 0) :
    controlledOn c M ∈ Matrix.unitaryGroup (Qubits N) ℂ := by
  have hMM : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  rw [Matrix.mul_apply]
  simp only [Matrix.star_apply, controlledOn, Matrix.of_apply]
  have h2 := congrFun (congrFun hMM x) x'
  rw [Matrix.mul_apply] at h2
  simp only [Matrix.star_apply] at h2
  by_cases hx : x c = true
  · by_cases hx' : x' c = true
    · rw [Matrix.one_apply] at h2
      rw [Matrix.one_apply, ← h2]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y c = true
      · rw [if_pos hy, if_pos hy]
      · rw [if_neg hy, if_neg hy, hMc y x (by rw [hx]; exact hy), Matrix.one_apply,
          if_neg (fun h : y = x => hy (by rw [h]; exact hx))]
        simp
    · rw [Matrix.one_apply, if_neg (fun h : x = x' => hx' (by rw [← h]; exact hx))]
      apply Finset.sum_eq_zero
      intro y _
      by_cases hy : y c = true
      · rw [if_pos hy, if_pos hy, hMc y x' (by rw [hy]; exact fun h => hx' h.symm), mul_zero]
      · rw [if_neg hy, if_neg hy, Matrix.one_apply, if_neg (fun h : y = x => hy (by rw [h]; exact hx))]
        simp
  · rw [Finset.sum_eq_single x]
    · rw [if_neg hx, if_neg hx, Matrix.one_apply_eq, star_one, one_mul]
    · intro y _ hy
      by_cases hyc : y c = true
      · rw [if_pos hyc, if_pos hyc, hMc y x (by rw [hyc]; exact fun h => hx h.symm), star_zero, zero_mul]
      · rw [if_neg hyc, if_neg hyc, Matrix.one_apply, if_neg hy]; simp
    · simp

lemma instr_unitary {N : ℕ} (i : Instr Unit (fun _ => Nat.clog 2 m + 1) N) (z : Fin m → Bool) :
    i.mat (bitOrc m z) ∈ Matrix.unitaryGroup (Qubits N) ℂ := by
  cases i with
  | gate k hk w V hV => exact applyOn_unitary w V hV
  | query o adj ctrl w hc =>
    have hV : (if adj then (bitOrc m z o)ᴴ else bitOrc m z o) ∈
        Matrix.unitaryGroup (Qubits (Nat.clog 2 m + 1)) ℂ := by
      cases adj
      · simpa [bitOrc] using bitOracle_unitary z
      · simp only [if_true, bitOrc]
        exact Unitary.star_mem (bitOracle_unitary z)
    cases ctrl with
    | none => exact applyOn_unitary w _ hV
    | some c =>
      apply controlledOn_unitary c _ (applyOn_unitary w _ hV)
      intro x x' hxx
      unfold applyOn
      simp only [Matrix.of_apply]
      rw [if_neg]
      intro h
      exact hxx (h c (hc c rfl))

lemma norm_act_unitary {N : ℕ} (U : Matrix (Qubits N) (Qubits N) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits N) ℂ) (ψ : EuclideanSpace ℂ (Qubits N)) :
    ‖act U ψ‖ = ‖ψ‖ := by
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h : ‖act U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    push_cast
    have hn : ∀ c : ℂ, ((‖c‖ : ℝ) : ℂ) ^ 2 = (starRingEnd ℂ) c * c := by
      intro c
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [hn]
    simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    have : ∀ x, (starRingEnd ℂ) (∑ y, U x y * ψ y) * ∑ y, U x y * ψ y =
        ∑ y, ∑ y', (starRingEnd ℂ) (ψ y) * ψ y' * ((starRingEnd ℂ) (U x y) * U x y') := by
      intro x
      rw [map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro y _; apply Finset.sum_congr rfl; intro y' _
      rw [map_mul]; ring
    simp only [this]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hc : ∀ y', ∑ x, (starRingEnd ℂ) (U x y) * U x y' = if y = y' then 1 else 0 := by
      intro y'
      have := congrFun (congrFun hUU y) y'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      simpa [Matrix.star_apply] using this
    simp only [hc, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma wireProj_split {N : ℕ} (w : Fin N) (ψ : EuclideanSpace ℂ (Qubits N)) :
    ‖act (wireProj w false) ψ‖ ^ 2 + ‖act (wireProj w true) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [act, wireProj, PiLp.toLp_apply, Matrix.mulVec_diagonal]
  cases x w <;> simp

lemma runs_norm {N : ℕ} (P : QProg Unit (fun _ => Nat.clog 2 m + 1) N 0) (z : Fin m → Bool) :
    ∀ ψ : EuclideanSpace ℂ (Qubits N),
      ((P.runs (bitOrc m z) ψ).map (fun r => ‖r.state‖ ^ 2)).sum = ‖ψ‖ ^ 2 := by
  induction P with
  | halt f out => intro ψ; simp [QProg.runs]
  | step i k ih =>
    intro ψ
    simp only [QProg.runs, List.map_map]
    rw [← norm_act_unitary _ (instr_unitary i z) ψ, ← ih]
    rfl
  | measure w k0 k1 ih0 ih1 =>
    intro ψ
    simp only [QProg.runs, List.map_append, List.sum_append]
    rw [ih0, ih1, wireProj_split]

end unit

section final
variable {m : ℕ}

lemma list_filter_map_eq {α β : Type*} (R : List α) (h : α → β) (p : β → Bool) (g : β → ℝ) :
    (R.filter (fun r => p (h r))).map (fun r => g (h r)) = ((R.map h).filter p).map g := by
  induction R with
  | nil => simp
  | cons a R ih =>
    simp only [List.filter_cons, List.map_cons]
    split_ifs <;> simp [ih]

lemma list_sum_split {α : Type*} (L : List α) (q : α → Bool) (g : α → ℝ) :
    ((L.filter (fun e => q e = true)).map g).sum + ((L.filter (fun e => q e = false)).map g).sum =
      (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    cases hq : q a
    · have e1 : decide (q a = true) = false := by simp [hq]
      have e2 : decide (q a = false) = true := by simp [hq]
      simp only [List.filter_cons, e1, e2, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.sum_cons]
      linarith
    · have e1 : decide (q a = true) = true := by simp [hq]
      have e2 : decide (q a = false) = false := by simp [hq]
      simp only [List.filter_cons, e1, e2, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.sum_cons]
      linarith

lemma list_sum_sign {α : Type*} (L : List α) (q : α → Bool) (g : α → ℝ) :
    (L.map (fun e => (if q e = true then (1 : ℝ) else -1) * g e)).sum =
      ((L.filter (fun e => q e = true)).map g).sum - ((L.filter (fun e => q e = false)).map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases hq : q a
    · have e1 : decide (q a = true) = false := by simp [hq]
      have e2 : decide (q a = false) = true := by simp [hq]
      simp only [List.filter_cons, e1, e2, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.sum_cons]
      ring
    · have e1 : decide (q a = true) = true := by simp [hq]
      have e2 : decide (q a = false) = false := by simp [hq]
      simp only [List.filter_cons, e1, e2, Bool.false_eq_true, if_false, if_true, List.map_cons,
        List.sum_cons]
      ring

lemma le_foldr_max (l : List ℕ) (a : ℕ) (ha : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact le_max_left _ _
    · exact le_trans (ih ha) (le_max_right _ _)

lemma LD_listsum {k : ℕ} {α : Type*} (L : List α) (F : α → (Fin m → Bool) → ℂ)
    (hF : ∀ e ∈ L, F e ∈ LD m k) : (fun z => (L.map (fun e => F e z)).sum) ∈ LD m k := by
  induction L with
  | nil => simpa using LD_const k 0
  | cons a L ih =>
    have h1 := hF a (List.mem_cons_self)
    have h2 := ih (fun e he => hF e (List.mem_cons_of_mem a he))
    have : (fun z => ((a :: L).map (fun e => F e z)).sum) = F a + fun z => (L.map (fun e => F e z)).sum := by
      funext z; simp
    rw [this]
    exact Submodule.add_mem _ h1 h2

lemma sgn_eq (z : Fin m → Bool) : sgn z = if parity z = true then -1 else 1 := by
  unfold sgn parity
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
  rw [neg_one_pow_eq_pow_mod_two]
  simp only [decide_eq_true_eq]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun i => z i = true).card with h | h
  · rw [h]; simp [h]
  · rw [h]; simp [h]

lemma list_cast_sum {α : Type*} (L : List α) (F : α → ℝ) :
    (((L.map F).sum : ℝ) : ℂ) = (L.map (fun e => (F e : ℂ))).sum := by
  induction L <;> simp [*]

lemma norm_sq_eq_sum {N : ℕ} (v : EuclideanSpace ℂ (Qubits N)) :
    (((‖v‖ ^ 2 : ℝ)) : ℂ) = ∑ x, star (v x) * v x := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  rfl

end final

end L66

open L66

theorem solution (m : ℕ) (𝒞 : BitAlg m)
    (h : ∀ z : Fin m → Bool, 1 / 2 < 𝒞.flagProb (bitOrc m z) (parity z)) :
    ∃ z : Fin m → Bool, (m : ℝ) / 2 ≤ (𝒞.queries (bitOrc m z) () : ℝ) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨fun i => i.elim0, by simp⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨L, hL1, hL2⟩ := runs_struct 𝒞.prog 0 (fun _ => zeroKet 𝒞.N) (fun x => LD_const 0 _)
  -- the flag probabilities
  have hflag : ∀ z f, 𝒞.flagProb (bitOrc m z) f =
      ((L.filter (fun e => e.1 = f)).map (fun e => ‖e.2.2 z‖ ^ 2)).sum := by
    intro z f
    unfold QueryAlg.flagProb QueryAlg.runs
    have := list_filter_map_eq (𝒞.prog.runs (bitOrc m z) (zeroKet 𝒞.N))
      (fun r => (r.flag, r.queries (), r.state)) (fun t => decide (t.1 = f)) (fun t => ‖t.2.2‖ ^ 2)
    simp only at this
    rw [this, hL1 z]
    rw [← list_filter_map_eq L (fun e => (e.1, e.2.1, e.2.2 z)) (fun t => decide (t.1 = f))
      (fun t => ‖t.2.2‖ ^ 2)]
  -- total probability one
  have htot : ∀ z, (L.map (fun e => ‖e.2.2 z‖ ^ 2)).sum = 1 := by
    intro z
    have h1 := runs_norm 𝒞.prog z (zeroKet 𝒞.N)
    have h2 := congrArg (List.map (fun t : Bool × ℕ × EuclideanSpace ℂ (Qubits 𝒞.N) => ‖t.2.2‖ ^ 2)) (hL1 z)
    simp only [List.map_map] at h2
    have h3 : ‖zeroKet 𝒞.N‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow, EuclideanSpace.norm_sq_eq]
      unfold zeroKet ket
      rw [Finset.sum_eq_single (fun _ : Fin 𝒞.N => false)]
      · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [h3, one_pow] at h1
    rw [← h1]
    have : (fun t : Run Unit 𝒞.N 0 => ‖t.state‖ ^ 2) =
        (fun t : Bool × ℕ × EuclideanSpace ℂ (Qubits 𝒞.N) => ‖t.2.2‖ ^ 2) ∘
          (fun r => (r.flag, r.queries (), r.state)) := rfl
    rw [this, ← List.map_map, hL1 z, List.map_map]
    rfl
  -- long runs vanish
  have hvan : ∀ e ∈ L, m ≤ 2 * e.2.1 → ∀ z, e.2.2 z = 0 := by
    intro e he hme z
    by_contra hne
    have hmem : (e.1, e.2.1, e.2.2 z) ∈ (𝒞.prog.runs (bitOrc m z) (zeroKet 𝒞.N)).map
        (fun r => (r.flag, r.queries (), r.state)) := by
      rw [hL1 z]; exact List.mem_map_of_mem he
    obtain ⟨r, hr, hreq⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hreq
    have hq : e.2.1 ≤ 𝒞.queries (bitOrc m z) () := by
      unfold QueryAlg.queries QueryAlg.runs
      rw [← hreq.2.1]
      apply le_foldr_max
      apply List.mem_map_of_mem
      rw [List.mem_filter]
      refine ⟨hr, ?_⟩
      simp only [decide_eq_true_eq]
      rw [hreq.2.2]; exact hne
    have := hcon z
    have : (e.2.1 : ℝ) < m / 2 := lt_of_le_of_lt (by exact_mod_cast hq) this
    have : 2 * e.2.1 < m := by
      have : (2 * e.2.1 : ℝ) < m := by linarith
      exact_mod_cast this
    omega
  -- the polynomial G
  set G : (Fin m → Bool) → ℂ := fun z =>
    (L.map (fun e => (if e.1 = true then (1 : ℂ) else -1) * ∑ x, star (e.2.2 z x) * e.2.2 z x)).sum
    with hG_def
  have hG : G ∈ LD m (m - 1) := by
    apply LD_listsum
    intro e he
    by_cases hlong : m ≤ 2 * e.2.1
    · have : (fun z => (if e.1 = true then (1 : ℂ) else -1) * ∑ x, star (e.2.2 z x) * e.2.2 z x) =
          fun _ => 0 := by
        funext z; rw [hvan e he hlong z]; simp
      rw [this]; exact LD_const _ 0
    · have hv := hL2 e he
      rw [Nat.zero_add] at hv
      have hsum : (fun z => ∑ x, star (e.2.2 z x) * e.2.2 z x) ∈ LD m (m - 1) := by
        apply LD_sum
        intro x _
        have := LD_mul (LD_star (hv x)) (hv x)
        exact LD_mono (by omega) this
      have : (fun z => (if e.1 = true then (1 : ℂ) else -1) * ∑ x, star (e.2.2 z x) * e.2.2 z x) =
          (if e.1 = true then (1 : ℂ) else -1) • (fun z => ∑ x, star (e.2.2 z x) * e.2.2 z x) := by
        funext z; simp
      rw [this]
      exact Submodule.smul_mem _ _ hsum
  have hzero := sum_sgn_LD (k := m - 1) (by omega) hG
  -- values of G
  have hGval : ∀ z, G z = ((𝒞.flagProb (bitOrc m z) true - 𝒞.flagProb (bitOrc m z) false : ℝ) : ℂ) := by
    intro z
    rw [hflag z true, hflag z false, ← list_sum_sign L (fun e => e.1) (fun e => ‖e.2.2 z‖ ^ 2),
      list_cast_sum]
    simp only [hG_def]
    congr 1
    apply List.map_congr_left
    intro e _
    rw [Complex.ofReal_mul, norm_sq_eq_sum]
    split_ifs <;> simp
  have hneg : ∀ z, (sgn z * G z).re < 0 := by
    intro z
    have hs := htot z
    have hsplit := list_sum_split L (fun e => e.1) (fun e => ‖e.2.2 z‖ ^ 2)
    rw [hs] at hsplit
    have ht := hflag z true
    have hf := hflag z false
    have hz := h z
    rw [hGval z, sgn_eq]
    by_cases hp : parity z = true
    · rw [if_pos hp]
      rw [hp] at hz
      simp only [neg_mul, one_mul, Complex.neg_re, Complex.ofReal_re]
      have : 𝒞.flagProb (bitOrc m z) true + 𝒞.flagProb (bitOrc m z) false = 1 := by
        rw [ht, hf]; exact hsplit
      linarith
    · rw [if_neg hp]
      have hp' : parity z = false := by simpa using hp
      rw [hp'] at hz
      simp only [one_mul, Complex.ofReal_re]
      have : 𝒞.flagProb (bitOrc m z) true + 𝒞.flagProb (bitOrc m z) false = 1 := by
        rw [ht, hf]; exact hsplit
      linarith
  have hre : (∑ z, sgn z * G z).re < 0 := by
    rw [Complex.re_sum]
    apply Finset.sum_neg (fun z _ => hneg z)
    exact Finset.univ_nonempty
  rw [hzero] at hre
  simp at hre
