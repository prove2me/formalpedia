-- Prove2me | solution 1 for AKNMixed.FQP.final_eq_of_perm
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:07:42.711111+00:00
-- url     : https://prove2.me/submissions/6bd49e6b-ea84-4c1a-b1dd-a82a2bc4e10c

import Mathlib
import Definitions.hex_90.hex_d5.Def_AKNMixed_FQP_QGate
import Definitions.hex_9d.hex_3f.Def_AKNMixed_FQP_ProbFun
import Definitions.hex_66.hex_4e.Def_AKNMixed_FQP_Circuit
import Definitions.hex_12.hex_63.Def_AKNMixed_FQP_Circuit_final

open QAlgorithms AKNMixed.FQP

namespace FinalEqOfPermAux

theorem overwrite_apply_mem {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) (i : Fin k) : overwrite w y a (w i) = a i := by
  have h : ∃ j, w j = w i := ⟨i, rfl⟩
  simp only [overwrite, dif_pos h]
  exact congrArg a (w.injective h.choose_spec)

theorem overwrite_apply_not {α : Type*} {k N : ℕ} (w : Fin k ↪ Fin N) (y : Fin N → α)
    (a : Fin k → α) (x : Fin N) (hx : x ∉ Set.range w) : overwrite w y a x = y x := by
  have h : ¬ ∃ j, w j = x := hx
  simp only [overwrite, dif_neg h]

theorem overwrite_comp_disj {α : Type*} {k₁ k₂ N : ℕ} (w₁ : Fin k₁ ↪ Fin N)
    (w₂ : Fin k₂ ↪ Fin N) (hw : Disjoint (Set.range w₁) (Set.range w₂)) (y : Fin N → α)
    (a : Fin k₁ → α) : overwrite w₁ y a ∘ w₂ = y ∘ w₂ := by
  funext j
  exact overwrite_apply_not w₁ y a (w₂ j)
    (Set.disjoint_right.mp hw ⟨j, rfl⟩)

theorem overwrite_comm {α : Type*} {k₁ k₂ N : ℕ} (w₁ : Fin k₁ ↪ Fin N)
    (w₂ : Fin k₂ ↪ Fin N) (hw : Disjoint (Set.range w₁) (Set.range w₂)) (y : Fin N → α)
    (a : Fin k₁ → α) (c : Fin k₂ → α) :
    overwrite w₂ (overwrite w₁ y a) c = overwrite w₁ (overwrite w₂ y c) a := by
  funext x
  by_cases h₁ : x ∈ Set.range w₁
  · obtain ⟨i, rfl⟩ := h₁
    rw [overwrite_apply_mem, overwrite_apply_not w₂ _ _ _ (Set.disjoint_left.mp hw ⟨i, rfl⟩),
      overwrite_apply_mem]
  · rw [overwrite_apply_not w₁ _ _ _ h₁]
    by_cases h₂ : x ∈ Set.range w₂
    · obtain ⟨j, rfl⟩ := h₂
      rw [overwrite_apply_mem, overwrite_apply_mem]
    · rw [overwrite_apply_not w₂ _ _ _ h₂, overwrite_apply_not w₂ _ _ _ h₂,
        overwrite_apply_not w₁ _ _ _ h₁]

theorem linear_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Superop ι ι)
    (h : IsLinearMap ℂ T) (M : Matrix ι ι ℂ) (r s : ι) :
    T M r s = ∑ a, ∑ b, M a b * T (Matrix.single a b 1) r s := by
  let φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ := IsLinearMap.mk' T h
  have hM : M = ∑ a, ∑ b, M a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    simp [Matrix.smul_single]
  have : T M = φ M := rfl
  conv_lhs => rw [this, hM]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rfl

theorem comm_aux {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (T₁ : Superop ι ι) (T₂ : Superop κ κ) (h₁ : IsLinearMap ℂ T₁) (h₂ : IsLinearMap ℂ T₂)
    (F : ι → ι → κ → κ → ℂ) (r s : ι) (p q : κ) :
    T₁ (Matrix.of fun a b => T₂ (Matrix.of fun c d => F a b c d) p q) r s =
      T₂ (Matrix.of fun c d => T₁ (Matrix.of fun a b => F a b c d) r s) p q := by
  obtain ⟨t₁, e₁⟩ : ∃ t : ι → ι → ℂ, ∀ M : Matrix ι ι ℂ, T₁ M r s = ∑ a, ∑ b, M a b * t a b :=
    ⟨_, fun M => linear_entry T₁ h₁ M r s⟩
  obtain ⟨t₂, e₂⟩ : ∃ t : κ → κ → ℂ, ∀ M : Matrix κ κ ℂ, T₂ M p q = ∑ c, ∑ d, M c d * t c d :=
    ⟨_, fun M => linear_entry T₂ h₂ M p q⟩
  simp only [e₁, e₂, Matrix.of_apply, Finset.sum_mul]
  calc _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d * t₂ c d * t₁ a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d * t₂ c d * t₁ a b := Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          ring

theorem embedOn_comm' {N k₁ k₂ : ℕ} (w₁ : Fin k₁ ↪ Fin N) (w₂ : Fin k₂ ↪ Fin N)
    (hw : Disjoint (Set.range w₁) (Set.range w₂))
    (T₁ : Superop (Qubits k₁) (Qubits k₁)) (T₂ : Superop (Qubits k₂) (Qubits k₂))
    (h₁ : IsLinearMap ℂ T₁) (h₂ : IsLinearMap ℂ T₂) :
    embedOn w₁ T₁ ∘ embedOn w₂ T₂ = embedOn w₂ T₂ ∘ embedOn w₁ T₁ := by
  funext X
  ext y z
  simp only [Function.comp_apply, embedOn, Matrix.of_apply,
    overwrite_comp_disj w₁ w₂ hw, overwrite_comp_disj w₂ w₁ hw.symm,
    overwrite_comm w₁ w₂ hw]
  exact comm_aux T₁ T₂ h₁ h₂ _ _ _ _ _

theorem consumeProduce_linear {k l : ℕ} (T : Superop (Qubits k) (Qubits l))
    (h : IsLinearMap ℂ T) : IsLinearMap ℂ (consumeProduce T) := by
  constructor
  · intro X Y
    ext y z
    simp only [consumeProduce, Matrix.of_apply, Matrix.add_apply]
    split_ifs
    · have e : (Matrix.of fun a b => ∑ c : Qubits l,
            (X (Fin.append a c) (Fin.append b c) + Y (Fin.append a c) (Fin.append b c))) =
          (Matrix.of fun a b => ∑ c : Qubits l, X (Fin.append a c) (Fin.append b c)) +
            (Matrix.of fun a b => ∑ c : Qubits l, Y (Fin.append a c) (Fin.append b c)) := by
        ext a b; simp [Finset.sum_add_distrib]
      rw [e, h.map_add]; rfl
    · simp
  · intro c X
    ext y z
    simp only [consumeProduce, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs
    · have e : (Matrix.of fun a b => ∑ d : Qubits l,
            c * X (Fin.append a d) (Fin.append b d)) =
          c • (Matrix.of fun a b => ∑ d : Qubits l, X (Fin.append a d) (Fin.append b d)) := by
        ext a b; simp [Finset.mul_sum]
      rw [e, h.map_smul]; rfl
    · simp

theorem subroutineGate_linear {m p : ℕ} (f : ProbFun m p) :
    IsLinearMap ℂ (subroutineGate f) := by
  constructor
  · intro X Y
    simp [subroutineGate, Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  · intro c X
    simp [subroutineGate, Finset.smul_sum, smul_comm c]

variable {m p : ℕ} {G : Set QGate} {S : Set (ProbFun m p)} {N : ℕ}

theorem op_linear (hG : ∀ g ∈ G, g.IsQuantum) (o : Op G S) : IsLinearMap ℂ o.superop := by
  rcases o with ⟨g, hg⟩ | ⟨s, hs⟩
  · exact (hG g hg).1
  · have hl := subroutineGate_linear s
    constructor
    · intro X Y
      ext y z
      simp only [Op.superop, Matrix.of_apply, Matrix.add_apply]
      rw [← Matrix.add_apply, ← hl.map_add]
      rfl
    · intro c X
      ext y z
      simp only [Op.superop, Matrix.of_apply, Matrix.smul_apply]
      rw [← Matrix.smul_apply, ← hl.map_smul]
      rfl

theorem range_wires (v : Node G S N) :
    Set.range v.wires = Set.range v.ins ∪ Set.range v.outs := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, rfl⟩
    | right j => exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact ⟨_, rfl⟩

theorem outs_disj_born : ∀ (l : List (Node G S N)) (born live R : Set (Fin N)),
    Node.ValidRun l born live R → ∀ u ∈ l, Disjoint (Set.range u.outs) born
  | [], _, _, _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, born, live, R, ⟨_, h2, h3⟩, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h2
    · exact (outs_disj_born vs _ _ R h3 u hu).mono_right Set.subset_union_left

theorem not_mem_ins : ∀ (l : List (Node G S N)) (born live R : Set (Fin N)),
    Node.ValidRun l born live R → ∀ w, w ∈ born → w ∉ live → ∀ u ∈ l, w ∉ Set.range u.ins
  | [], _, _, _, _, _, _, _, u, hu => absurd hu List.not_mem_nil
  | v :: vs, born, live, R, ⟨h1, h2, h3⟩, w, hb, hl, u, hu => by
    have hv : w ∉ Set.range v.ins := fun h => hl (h1 h)
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hv
    · refine not_mem_ins vs _ _ R h3 w (Or.inl hb) ?_ u hu
      rintro (⟨hl', _⟩ | ho)
      · exact hl hl'
      · exact Set.disjoint_left.mp h2 ho hb

theorem front_disj : ∀ (A : List (Node G S N)) (v : Node G S N) (B : List (Node G S N))
    (born live R : Set (Fin N)), live ⊆ born → Node.ValidRun (A ++ v :: B) born live R →
    ∀ u ∈ A, Disjoint (Set.range v.wires) (Set.range u.ins)
  | [], _, _, _, _, _, _, _, u, hu => absurd hu List.not_mem_nil
  | a :: A, v, B, born, live, R, hlb, ⟨h1, h2, h3⟩, u, hu => by
    have hlb' : (live \ Set.range a.ins) ∪ Set.range a.outs ⊆ born ∪ Set.range a.outs :=
      Set.union_subset_union_left _ (Set.sdiff_subset.trans hlb)
    have hvm : v ∈ A ++ v :: B := List.mem_append_right _ List.mem_cons_self
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [range_wires]
      refine Set.disjoint_union_left.mpr ⟨?_, ?_⟩
      · rw [Set.disjoint_right]
        intro w hw hwv
        refine not_mem_ins _ _ _ R h3 w (Or.inl (hlb (h1 hw))) ?_ v hvm hwv
        rintro (⟨_, h⟩ | h)
        · exact h hw
        · exact Set.disjoint_left.mp h2 h (hlb (h1 hw))
      · exact (outs_disj_born _ _ _ R h3 v hvm).mono_right
          ((h1.trans hlb).trans Set.subset_union_left)
    · exact front_disj A v B _ _ R hlb' h3 u hu

theorem validRun_swap (a b : Node G S N) (rest : List (Node G S N)) (born live R : Set (Fin N))
    (hab : Disjoint (Set.range a.wires) (Set.range b.wires))
    (h : Node.ValidRun (a :: b :: rest) born live R) :
    Node.ValidRun (b :: a :: rest) born live R := by
  obtain ⟨ha1, ha2, hb1, hb2, h⟩ := h
  rw [range_wires, range_wires] at hab
  simp only [Set.disjoint_union_left, Set.disjoint_union_right] at hab
  obtain ⟨⟨hii, hoi⟩, hio, hoo⟩ := hab
  refine ⟨?_, hb2.mono_right Set.subset_union_left, ?_, ?_, ?_⟩
  · intro x hx
    rcases hb1 hx with ⟨h, _⟩ | h
    · exact h
    · exact absurd hx (Set.disjoint_left.mp hoi h)
  · intro x hx
    exact Or.inl ⟨ha1 hx, fun h => Set.disjoint_left.mp hii hx h⟩
  · exact Set.disjoint_union_right.mpr ⟨ha2, hoo⟩
  · convert h using 1
    · exact Set.union_right_comm _ _ _
    · ext x
      have e1 := fun (hx : x ∈ Set.range a.ins) => Set.disjoint_left.mp hii hx
      have e2 := fun (hx : x ∈ Set.range a.ins) => Set.disjoint_left.mp hio hx
      have e3 := fun (hx : x ∈ Set.range a.outs) => Set.disjoint_left.mp hoi hx
      have e4 := fun (hx : x ∈ Set.range a.outs) => Set.disjoint_left.mp hoo hx
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto

theorem validRun_bubble : ∀ (A : List (Node G S N)) (v : Node G S N) (B : List (Node G S N))
    (born live R : Set (Fin N)), (∀ u ∈ A, Disjoint (Set.range u.wires) (Set.range v.wires)) →
    Node.ValidRun (A ++ v :: B) born live R → Node.ValidRun (v :: (A ++ B)) born live R
  | [], _, _, _, _, _, _, h => h
  | a :: A, v, B, born, live, R, hd, ⟨h1, h2, h3⟩ => by
    have ih := validRun_bubble A v B _ _ R (fun u hu => hd u (List.mem_cons_of_mem _ hu)) h3
    exact validRun_swap a v (A ++ B) born live R (hd a List.mem_cons_self) ⟨h1, h2, ih⟩

theorem foldl_move (hlin : ∀ v : Node G S N, IsLinearMap ℂ (consumeProduce v.op.superop)) :
    ∀ (A : List (Node G S N)) (v : Node G S N) (B : List (Node G S N))
    (ρ : Matrix (Qubits N) (Qubits N) ℂ),
    (∀ u ∈ A, Disjoint (Set.range u.wires) (Set.range v.wires)) →
    (A ++ v :: B).foldl (fun X v => v.step X) ρ = (v :: (A ++ B)).foldl (fun X v => v.step X) ρ
  | [], _, _, _, _ => rfl
  | a :: A, v, B, ρ, hd => by
    have ih := foldl_move hlin A v B (a.step ρ) (fun u hu => hd u (List.mem_cons_of_mem _ hu))
    simp only [List.cons_append, List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    exact (congrFun (embedOn_comm' v.wires a.wires (hd a List.mem_cons_self).symm _ _
      (hlin v) (hlin a)) ρ)

theorem main (hlin : ∀ v : Node G S N, IsLinearMap ℂ (consumeProduce v.op.superop)) :
    ∀ (l l' : List (Node G S N)) (born live R R' : Set (Fin N)), l.Perm l' → live ⊆ born →
    Node.ValidRun l born live R → Node.ValidRun l' born live R' →
    ∀ ρ, l.foldl (fun X v => v.step X) ρ = l'.foldl (fun X v => v.step X) ρ
  | [], l', _, _, _, _, hp, _, _, _, ρ => by rw [List.nil_perm.mp hp]
  | v :: vs, l', born, live, R, R', hp, hlb, h, h', ρ => by
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hp.subset List.mem_cons_self)
    have hvs : vs.Perm (A ++ B) := (hp.trans List.perm_middle).cons_inv
    have hd : ∀ u ∈ A, Disjoint (Set.range u.wires) (Set.range v.wires) := by
      intro u hu
      rw [range_wires u, Set.disjoint_union_left]
      refine ⟨(front_disj A v B born live R' hlb h' u hu).symm, ?_⟩
      have hu' : u ∈ vs := hvs.symm.subset (List.mem_append_left _ hu)
      refine (outs_disj_born vs _ _ R h.2.2 u hu').mono_right ?_
      rw [range_wires]
      exact Set.union_subset_union_left _ (h.1.trans hlb)
    have hv' := validRun_bubble A v B born live R' hd h'
    have hlb' : (live \ Set.range v.ins) ∪ Set.range v.outs ⊆ born ∪ Set.range v.outs :=
      Set.union_subset_union_left _ (Set.sdiff_subset.trans hlb)
    rw [foldl_move hlin A v B ρ hd, List.foldl_cons, List.foldl_cons]
    exact main hlin vs (A ++ B) _ _ R R' hvs hlb' h.2.2 hv'.2.2 _

end FinalEqOfPermAux

open FinalEqOfPermAux in
theorem solution {m p : ℕ} {G : Set QGate} {S : Set (ProbFun m p)} {nIn r : ℕ}
    (hG : ∀ g ∈ G, g.IsQuantum) (Q : Circuit G S nIn r) (l' : List (Node G S Q.N))
    (hperm : Q.nodes.Perm l') (hQ : Q.WellFormed)
    (hQ' : ({ Q with nodes := l' } : Circuit G S nIn r).WellFormed) :
    ({ Q with nodes := l' } : Circuit G S nIn r).final = Q.final := by
  funext ρ
  exact (main (fun v => consumeProduce_linear _ (op_linear hG v.op)) Q.nodes l' _ _ _ _ hperm
    subset_rfl hQ.2 hQ'.2 ρ).symm
