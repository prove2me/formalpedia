-- Prove2me | solution 2 for InvariantMoneySecurity.Decomposition.security_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:05:21.386699+00:00
-- url     : https://prove2.me/submissions/4d7ada23-2b90-47d4-8a9f-e7f05f9f8b3f

import Definitions.hex_36.hex_6d.Def_InvariantMoneySecurity_Decomposition_RegisterOps
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_ee.hex_d3.Def_InvariantMoneySecurity_Decomposition_UniformCircuits
import Definitions.hex_59.hex_c9.Def_InvariantMoneySecurity_Decomposition_MintVerifier
set_option autoImplicit false
noncomputable section
namespace InvariantMoneySecurity.Decomposition
namespace QC
def permMat (π : Bits 2 → Bits 2) : Matrix (Bits 2) (Bits 2) ℂ :=
  fun a b => if a = π b then 1 else 0
def cnotMap (b : Bits 2) : Bits 2 := fun k => if k = 0 then b 0 else xor (b 0) (b 1)
def swapMap (b : Bits 2) : Bits 2 := fun k => if k = 0 then b 1 else b 0
theorem cnotMap_involutive : Function.Involutive cnotMap := by
  intro b; funext k; fin_cases k <;> simp [cnotMap]
theorem swapMap_involutive : Function.Involutive swapMap := by
  intro b; funext k; fin_cases k <;> simp [swapMap]
theorem permMat_unitary (π : Bits 2 → Bits 2) (hπ : Function.Involutive π) :
    (permMat π).conjTranspose * permMat π = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (π a)]
  · by_cases h : a = b
    · subst h; simp
    · have : π a ≠ π b := fun e => h (hπ.injective e)
      simp [this, h]
  · intro c _ hc; simp [hc]
  · simp
def pairEmb {W : ℕ} (c t : Fin W) (h : c ≠ t) : Fin 2 ↪ Fin W :=
  ⟨fun k => if k = 0 then c else t, by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp_all [eq_comm]⟩
def permGate {W : ℕ} (π : Bits 2 → Bits 2) (hπ : Function.Involutive π)
    (c t : Fin W) (h : c ≠ t) : LocalGate W where
  arity := 2
  arity_le := by norm_num
  wires := pairEmb c t h
  matrix := permMat π
  unitary := permMat_unitary π hπ
def liftGate {w W : ℕ} (e : Fin w ↪ Fin W) (g : LocalGate w) : LocalGate W where
  arity := g.arity
  arity_le := g.arity_le
  wires := g.wires.trans e
  matrix := g.matrix
  unitary := g.unitary
def emb1 {w : ℕ} (W' : ℕ) (hW : w ≤ W') : Fin w ↪ Fin (W' + W') :=
  (Fin.castLEEmb hW).trans (Fin.castAddEmb W')
def emb2 {w : ℕ} (W' : ℕ) (hW : w ≤ W') : Fin w ↪ Fin (W' + W') :=
  (Fin.castLEEmb hW).trans (Fin.natAddEmb W')
theorem castAdd_ne_natAdd (W' : ℕ) (j k : Fin W') :
    Fin.castAdd W' j ≠ Fin.natAdd W' k := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega
def cnotGate (W' : ℕ) (j : Fin W') : LocalGate (W' + W') :=
  permGate cnotMap cnotMap_involutive (Fin.castAdd W' j) (Fin.natAdd W' j)
    (castAdd_ne_natAdd W' j j)
def swapGate (W' : ℕ) (j : Fin W') : LocalGate (W' + W') :=
  permGate swapMap swapMap_involutive (Fin.castAdd W' j) (Fin.natAdd W' j)
    (castAdd_ne_natAdd W' j j)
def cnotLayer (W' : ℕ) : List (LocalGate (W' + W')) := List.ofFn (cnotGate W')
def swapLayer (W' : ℕ) : List (LocalGate (W' + W')) := List.ofFn (swapGate W')
def doubleOut {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    Fin (o + o) ↪ Fin (W' + W') :=
  ⟨Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j)), by
    intro x y
    refine Fin.addCases (fun j => ?_) (fun j => ?_) x <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) y <;>
      intro hxy <;>
      simp only [Fin.append_left, Fin.append_right] at hxy
    · have := (emb2 W' hW).injective hxy
      rw [C.outputWire.injective this]
    · exfalso
      have h1 := congrArg Fin.val hxy
      have h2 := (C.outputWire k).isLt
      simp [emb1, emb2] at h1
      omega
    · exfalso
      have h1 := congrArg Fin.val hxy
      have h2 := (C.outputWire j).isLt
      simp [emb1, emb2] at h1
      omega
    · have := (emb1 W' hW).injective hxy
      rw [C.outputWire.injective this]⟩
def doubleCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') : Circuit i (o + o) where
  width := W' + W'
  inputWire := C.inputWire.trans (emb1 W' hW)
  outputWire := doubleOut C W' hW
  gates := cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW)) ++ swapLayer W' ++
    C.gates.map (liftGate (emb1 W' hW))
def measCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') : Circuit i o where
  width := W' + W'
  inputWire := C.inputWire.trans (emb1 W' hW)
  outputWire := C.outputWire.trans (emb1 W' hW)
  gates := cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW))
def marginalCircuit {i o : ℕ} (C : Circuit i (o + o)) : Circuit i o where
  width := C.width
  inputWire := C.inputWire
  outputWire := (Fin.castAddEmb o).trans C.outputWire
  gates := C.gates
end QC
end InvariantMoneySecurity.Decomposition
set_option autoImplicit false
noncomputable section
namespace InvariantMoneySecurity.Decomposition
namespace QC
def semAgree {w W : ℕ} (e : Fin w ↪ Fin W) (A B : Bits W) : Prop :=
  ∀ j, j ∉ Set.range e → A j = B j
instance semAgreeDec {w W : ℕ} (e : Fin w ↪ Fin W) (A B : Bits W) : Decidable (semAgree e A B) :=
  Classical.dec _
theorem semAgree_comm {w W : ℕ} (e : Fin w ↪ Fin W) (A B : Bits W) :
    semAgree e A B ↔ semAgree e B A :=
  ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
theorem semAgree_trans {w W : ℕ} {e : Fin w ↪ Fin W} {A B C : Bits W}
    (h1 : semAgree e A B) (h2 : semAgree e B C) : semAgree e A C :=
  fun j hj => (h1 j hj).trans (h2 j hj)
theorem semExt_comp {w W : ℕ} (e : Fin w ↪ Fin W) (c : Bits w) (A : Bits W) :
    Function.extend e c A ∘ e = c := by
  funext k; exact e.injective.extend_apply c A k
theorem semExt_off {w W : ℕ} (e : Fin w ↪ Fin W) (c : Bits w) (A : Bits W) (j : Fin W)
    (hj : j ∉ Set.range e) : Function.extend e c A j = A j :=
  Function.extend_apply' c A j (by simpa [Set.mem_range] using hj)
theorem semAgree_ext {w W : ℕ} (e : Fin w ↪ Fin W) (c : Bits w) (A : Bits W) :
    semAgree e A (Function.extend e c A) :=
  fun j hj => (semExt_off e c A j hj).symm
theorem semEq_ext_iff {w W : ℕ} (e : Fin w ↪ Fin W) (B : Bits W) (c : Bits w) (A : Bits W) :
    B = Function.extend e c A ↔ B ∘ e = c ∧ semAgree e A B := by
  constructor
  · rintro rfl; exact ⟨semExt_comp e c A, semAgree_ext e c A⟩
  · rintro ⟨h1, h2⟩
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hj
      rw [e.injective.extend_apply, ← h1]; rfl
    · rw [semExt_off e c A j hj, h2 j hj]
theorem semSum_agree {w W : ℕ} (e : Fin w ↪ Fin W) (A : Bits W) (F : Bits W → ℂ) :
    (∑ B, if semAgree e A B then F B else 0) = ∑ c : Bits w, F (Function.extend e c A) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun c => Function.extend e c A) (fun B => B ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro c _; simp [semAgree_ext]
  · intro _ _; simp
  · intro c _; exact semExt_comp e c A
  · intro B hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
    exact ((semEq_ext_iff e B (B ∘ e) A).2 ⟨rfl, hB⟩).symm
  · intro _ _; rfl
def liftM {w W : ℕ} (e : Fin w ↪ Fin W) (X : Matrix (Bits w) (Bits w) ℂ) :
    Matrix (Bits W) (Bits W) ℂ :=
  fun A B => if semAgree e A B then X (A ∘ e) (B ∘ e) else 0
theorem liftM_mul {w W : ℕ} (e : Fin w ↪ Fin W) (X Y : Matrix (Bits w) (Bits w) ℂ) :
    liftM e X * liftM e Y = liftM e (X * Y) := by
  ext A B
  simp only [Matrix.mul_apply, liftM]
  by_cases hAB : semAgree e A B
  · rw [if_pos hAB]
    have : ∀ C, ((if semAgree e A C then X (A ∘ e) (C ∘ e) else 0) *
        (if semAgree e C B then Y (C ∘ e) (B ∘ e) else 0)) =
        if semAgree e A C then X (A ∘ e) (C ∘ e) * Y (C ∘ e) (B ∘ e) else 0 := by
      intro C
      by_cases hAC : semAgree e A C
      · have hCB : semAgree e C B :=
          semAgree_trans ((semAgree_comm e A C).1 hAC) hAB
        simp [hAC, hCB]
      · simp [hAC]
    simp_rw [this]
    rw [semSum_agree e A (fun C => X (A ∘ e) (C ∘ e) * Y (C ∘ e) (B ∘ e))]
    simp only [semExt_comp]
  · rw [if_neg hAB]
    apply Finset.sum_eq_zero
    intro C _
    by_cases hAC : semAgree e A C
    · have hCB : ¬ semAgree e C B := fun h => hAB (semAgree_trans hAC h)
      simp [hCB]
    · simp [hAC]
theorem liftM_one {w W : ℕ} (e : Fin w ↪ Fin W) : liftM e 1 = 1 := by
  ext A B
  simp only [liftM, Matrix.one_apply]
  by_cases hAB : A = B
  · subst hAB; simp [semAgree]
  · rw [if_neg hAB]
    by_cases h : semAgree e A B
    · rw [if_pos h, if_neg]
      intro h2; apply hAB; funext j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hj; exact congrFun h2 k
      · exact h j hj
    · rw [if_neg h]
theorem liftM_trans {u w W : ℕ} (f : Fin u ↪ Fin w) (e : Fin w ↪ Fin W)
    (X : Matrix (Bits u) (Bits u) ℂ) : liftM (f.trans e) X = liftM e (liftM f X) := by
  ext A B
  simp only [liftM]
  have key : semAgree (f.trans e) A B ↔ semAgree e A B ∧ semAgree f (A ∘ e) (B ∘ e) := by
    constructor
    · intro h
      refine ⟨fun j hj => h j ?_, fun k hk => h (e k) ?_⟩
      · rintro ⟨m, rfl⟩; exact hj ⟨f m, rfl⟩
      · rintro ⟨m, hm⟩; exact hk ⟨m, e.injective hm⟩
    · rintro ⟨h1, h2⟩ j hj
      by_cases hje : j ∈ Set.range e
      · obtain ⟨k, rfl⟩ := hje
        exact h2 k (by rintro ⟨m, rfl⟩; exact hj ⟨m, rfl⟩)
      · exact h1 j hje
  by_cases h1 : semAgree e A B
  · by_cases h2 : semAgree f (A ∘ e) (B ∘ e)
    · rw [if_pos (key.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]; rfl
    · rw [if_neg (fun h => h2 (key.1 h).2), if_pos h1, if_neg h2]
  · rw [if_neg (fun h => h1 (key.1 h).1), if_neg h1]
theorem gate_operator_eq {W : ℕ} (g : LocalGate W) : g.operator = liftM g.wires g.matrix := by
  ext A B
  simp only [LocalGate.operator, liftM]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl
theorem liftGate_operator {w W : ℕ} (e : Fin w ↪ Fin W) (g : LocalGate w) :
    (liftGate e g).operator = liftM e g.operator := by
  rw [gate_operator_eq, gate_operator_eq, ← liftM_trans]; rfl
def semOp {W : ℕ} (gs : List (LocalGate W)) : Matrix (Bits W) (Bits W) ℂ :=
  gs.foldl (fun U g => g.operator * U) 1
theorem semFoldl {W : ℕ} (gs : List (LocalGate W)) (U0 : Matrix (Bits W) (Bits W) ℂ) :
    gs.foldl (fun U g => g.operator * U) U0 = semOp gs * U0 := by
  induction gs generalizing U0 with
  | nil => simp [semOp]
  | cons g gs ih =>
    simp only [List.foldl_cons, semOp]
    rw [ih, ih (g.operator * 1), Matrix.mul_one, Matrix.mul_assoc]
theorem semOp_cons {W : ℕ} (g : LocalGate W) (gs : List (LocalGate W)) :
    semOp (g :: gs) = semOp gs * g.operator := by
  simp only [semOp, List.foldl_cons]
  rw [semFoldl, Matrix.mul_one]; rfl
theorem semOp_append {W : ℕ} (l1 l2 : List (LocalGate W)) :
    semOp (l1 ++ l2) = semOp l2 * semOp l1 := by
  simp only [semOp, List.foldl_append]
  rw [semFoldl]; rfl
theorem semOp_map_lift {w W : ℕ} (e : Fin w ↪ Fin W) (gs : List (LocalGate w)) :
    semOp (gs.map (liftGate e)) = liftM e (semOp gs) := by
  induction gs with
  | nil => simp [semOp, liftM_one]
  | cons g gs ih =>
    rw [List.map_cons, semOp_cons, semOp_cons, ih, liftGate_operator, liftM_mul]
theorem circuit_operator_eq {i o : ℕ} (C : Circuit i o) : C.operator = semOp C.gates := rfl
def permM {W : ℕ} (σ : Bits W → Bits W) : Matrix (Bits W) (Bits W) ℂ :=
  fun A B => if A = σ B then 1 else 0
theorem permM_mul {W : ℕ} (σ τ : Bits W → Bits W) : permM σ * permM τ = permM (σ ∘ τ) := by
  ext A B
  simp only [Matrix.mul_apply, permM, Function.comp_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (τ B)]
  simp
theorem mul_permM_apply {W : ℕ} (X : Matrix (Bits W) (Bits W) ℂ) (σ : Bits W → Bits W)
    (A B : Bits W) : (X * permM σ) A B = X A (σ B) := by
  simp only [Matrix.mul_apply, permM, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (σ B)]
  simp
theorem permM_id {W : ℕ} : permM (id : Bits W → Bits W) = 1 := by
  ext A B; simp [permM, Matrix.one_apply]
def gateAct {W : ℕ} (π : Bits 2 → Bits 2) (c t : Fin W) (h : c ≠ t) (s : Bits W) : Bits W :=
  Function.extend (pairEmb c t h) (π (s ∘ pairEmb c t h)) s
theorem permGate_operator {W : ℕ} (π : Bits 2 → Bits 2) (hπ : Function.Involutive π)
    (c t : Fin W) (h : c ≠ t) :
    (permGate π hπ c t h).operator = permM (gateAct π c t h) := by
  rw [gate_operator_eq]
  ext A B
  simp only [liftM, permM, gateAct, permGate, permMat]
  have key := semEq_ext_iff (pairEmb c t h) A (π (B ∘ pairEmb c t h)) B
  rw [semAgree_comm] at key
  simp only [key]
  by_cases h1 : semAgree (pairEmb c t h) A B <;>
    by_cases h2 : A ∘ pairEmb c t h = π (B ∘ pairEmb c t h) <;> simp [h1, h2] <;> assumption
theorem pairEmb_zero {W : ℕ} (c t : Fin W) (h : c ≠ t) : pairEmb c t h 0 = c := rfl
theorem pairEmb_one {W : ℕ} (c t : Fin W) (h : c ≠ t) : pairEmb c t h 1 = t := rfl
theorem gateAct_apply {W : ℕ} (π : Bits 2 → Bits 2) (c t : Fin W) (h : c ≠ t) (s : Bits W)
    (J : Fin W) :
    gateAct π c t h s J =
      if J = c then π (s ∘ pairEmb c t h) 0 else if J = t then π (s ∘ pairEmb c t h) 1 else s J := by
  unfold gateAct
  by_cases hc : J = c
  · rw [if_pos hc, hc]
    exact (pairEmb c t h).injective.extend_apply _ _ 0
  · rw [if_neg hc]
    by_cases ht : J = t
    · rw [if_pos ht, ht]
      exact (pairEmb c t h).injective.extend_apply _ _ 1
    · rw [if_neg ht]
      apply semExt_off
      rintro ⟨k, hk⟩
      fin_cases k
      · exact hc (by rw [← hk]; exact pairEmb_zero c t h)
      · exact ht (by rw [← hk]; exact pairEmb_one c t h)
theorem comp_pairEmb {W : ℕ} (c t : Fin W) (h : c ≠ t) (s : Bits W) :
    s ∘ pairEmb c t h = fun k => if k = 0 then s c else s t := by
  funext k; fin_cases k <;> rfl
theorem semNatAdd_ne_castAdd (W' : ℕ) (j k : Fin W') : Fin.natAdd W' j ≠ Fin.castAdd W' k :=
  fun h => castAdd_ne_natAdd W' k j h.symm
theorem cnotAct_apply (W' : ℕ) (j : Fin W') (s : Bits (W' + W')) (J : Fin (W' + W')) :
    gateAct cnotMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s J =
      if J = Fin.natAdd W' j then xor (s (Fin.castAdd W' j)) (s (Fin.natAdd W' j)) else s J := by
  rw [gateAct_apply, comp_pairEmb]
  by_cases hc : J = Fin.castAdd W' j
  · rw [if_pos hc, if_neg (by rw [hc]; exact castAdd_ne_natAdd W' j j), hc]; rfl
  · rw [if_neg hc]
    by_cases ht : J = Fin.natAdd W' j
    · rw [if_pos ht, if_pos ht]; rfl
    · rw [if_neg ht, if_neg ht]
theorem swapAct_apply (W' : ℕ) (j : Fin W') (s : Bits (W' + W')) (J : Fin (W' + W')) :
    gateAct swapMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s J =
      if J = Fin.castAdd W' j then s (Fin.natAdd W' j)
      else if J = Fin.natAdd W' j then s (Fin.castAdd W' j) else s J := by
  rw [gateAct_apply, comp_pairEmb]
  by_cases hc : J = Fin.castAdd W' j
  · rw [if_pos hc, if_pos hc]; rfl
  · rw [if_neg hc, if_neg hc]
    by_cases ht : J = Fin.natAdd W' j
    · rw [if_pos ht, if_pos ht]; rfl
    · rw [if_neg ht, if_neg ht]
def cnL {W' : ℕ} (l : List (Fin W')) (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (leftBits s)
    (fun k => if k ∈ l then xor (s (Fin.natAdd W' k)) (s (Fin.castAdd W' k)) else s (Fin.natAdd W' k))
def swL {W' : ℕ} (l : List (Fin W')) (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (fun k => if k ∈ l then s (Fin.natAdd W' k) else s (Fin.castAdd W' k))
    (fun k => if k ∈ l then s (Fin.castAdd W' k) else s (Fin.natAdd W' k))
theorem appendBits_castAdd {a b : ℕ} (x : Bits a) (y : Bits b) (k : Fin a) :
    appendBits x y (Fin.castAdd b k) = x k := by simp [-Fin.natAdd_eq_addNat, appendBits]
theorem appendBits_natAdd {a b : ℕ} (x : Bits a) (y : Bits b) (k : Fin b) :
    appendBits x y (Fin.natAdd a k) = y k := by simp [-Fin.natAdd_eq_addNat, appendBits]
theorem cnL_nil {W' : ℕ} : (cnL ([] : List (Fin W'))) = id := by
  funext s J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J <;>
    simp [-Fin.natAdd_eq_addNat, cnL, appendBits_castAdd, appendBits_natAdd, leftBits]
theorem swL_nil {W' : ℕ} : (swL ([] : List (Fin W'))) = id := by
  funext s J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J <;>
    simp [-Fin.natAdd_eq_addNat, swL, appendBits_castAdd, appendBits_natAdd]
theorem cnL_step {W' : ℕ} (j : Fin W') (l : List (Fin W')) (hj : j ∉ l) (s : Bits (W' + W')) :
    cnL l (gateAct cnotMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s) =
      cnL (j :: l) s := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp [-Fin.natAdd_eq_addNat, cnL, appendBits_castAdd, leftBits, cnotAct_apply, castAdd_ne_natAdd]
  · simp only [cnL, appendBits_natAdd, cnotAct_apply, semNatAdd_ne_castAdd, if_false,
      List.mem_cons]
    by_cases hk : k = j
    · subst hk; simp [-Fin.natAdd_eq_addNat, hj, Bool.xor_comm]
    · have : Fin.natAdd W' k ≠ Fin.natAdd W' j := fun h => hk ((Fin.natAdd_inj _).1 h)
      simp [-Fin.natAdd_eq_addNat, hk, this, castAdd_ne_natAdd]
theorem swL_step {W' : ℕ} (j : Fin W') (l : List (Fin W')) (hj : j ∉ l) (s : Bits (W' + W')) :
    swL l (gateAct swapMap (Fin.castAdd W' j) (Fin.natAdd W' j) (castAdd_ne_natAdd W' j j) s) =
      swL (j :: l) s := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp only [swL, appendBits_castAdd, swapAct_apply, List.mem_cons]
    by_cases hk : k = j
    · subst hk; simp [-Fin.natAdd_eq_addNat, hj, semNatAdd_ne_castAdd]
    · have h1 : Fin.castAdd W' k ≠ Fin.castAdd W' j := fun h => hk (Fin.castAdd_inj.1 h)
      have h2 : Fin.natAdd W' k ≠ Fin.natAdd W' j := fun h => hk ((Fin.natAdd_inj _).1 h)
      simp [-Fin.natAdd_eq_addNat, hk, h1, h2, castAdd_ne_natAdd, semNatAdd_ne_castAdd]
  · simp only [swL, appendBits_natAdd, swapAct_apply, List.mem_cons]
    by_cases hk : k = j
    · subst hk; simp [-Fin.natAdd_eq_addNat, hj, semNatAdd_ne_castAdd]
    · have h1 : Fin.castAdd W' k ≠ Fin.castAdd W' j := fun h => hk (Fin.castAdd_inj.1 h)
      have h2 : Fin.natAdd W' k ≠ Fin.natAdd W' j := fun h => hk ((Fin.natAdd_inj _).1 h)
      simp [-Fin.natAdd_eq_addNat, hk, h1, h2, castAdd_ne_natAdd, semNatAdd_ne_castAdd]
theorem cnot_foldl {W' : ℕ} (l : List (Fin W')) (hl : l.Nodup) (τ : Bits (W' + W') → Bits (W' + W')) :
    (l.map (cnotGate W')).foldl (fun U g => g.operator * U) (permM τ) = permM (cnL l ∘ τ) := by
  induction l generalizing τ with
  | nil => simp [-Fin.natAdd_eq_addNat, cnL_nil]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.foldl_cons, cnotGate, permGate_operator, permM_mul, ih hl.2]
    congr 1
    funext s
    exact cnL_step j l hl.1 (τ s)
theorem swap_foldl {W' : ℕ} (l : List (Fin W')) (hl : l.Nodup) (τ : Bits (W' + W') → Bits (W' + W')) :
    (l.map (swapGate W')).foldl (fun U g => g.operator * U) (permM τ) = permM (swL l ∘ τ) := by
  induction l generalizing τ with
  | nil => simp [-Fin.natAdd_eq_addNat, swL_nil]
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.foldl_cons, swapGate, permGate_operator, permM_mul, ih hl.2]
    congr 1
    funext s
    exact swL_step j l hl.1 (τ s)
def cnAll {W' : ℕ} (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (leftBits s) (fun k => xor (s (Fin.natAdd W' k)) (s (Fin.castAdd W' k)))
def swAll {W' : ℕ} (s : Bits (W' + W')) : Bits (W' + W') :=
  appendBits (rightBits s) (leftBits s)
theorem semOp_cnotLayer (W' : ℕ) : semOp (cnotLayer W') = permM (cnAll (W' := W')) := by
  rw [semOp, cnotLayer, List.ofFn_eq_map, ← permM_id, cnot_foldl _ (List.nodup_finRange W')]
  congr 1
  funext s
  simp [-Fin.natAdd_eq_addNat, cnL, cnAll]
theorem semOp_swapLayer (W' : ℕ) : semOp (swapLayer W') = permM (swAll (W' := W')) := by
  rw [semOp, swapLayer, List.ofFn_eq_map, ← permM_id, swap_foldl _ (List.nodup_finRange W')]
  congr 1
  funext s
  simp only [Function.comp_apply, id]
  unfold swL
  simp only [List.mem_finRange, if_true]; rfl
def vstr {i o : ℕ} (C : Circuit i o) (a : Bits i) : Bits C.width :=
  Function.extend C.inputWire a (fun _ => false)
theorem initializer_eq {i o : ℕ} (C : Circuit i o) (A : Bits C.width) (a : Bits i) :
    C.initializer A a = if A = vstr C a then 1 else 0 := by
  have key := semEq_ext_iff C.inputWire A a (fun _ => false)
  unfold Circuit.initializer vstr
  simp only [semAgree] at key
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; rw [key]; exact ⟨h1.1, fun j hj => (h1.2 j hj).symm⟩
  · exfalso; apply h1; rw [key] at h2; exact ⟨h2.1, fun j hj => (h2.2 j hj).symm⟩
  · rfl
theorem mul_initializer_apply {i o : ℕ} (C : Circuit i o)
    (X : Matrix (Bits C.width) (Bits C.width) ℂ) (A : Bits C.width) (a : Bits i) :
    (X * C.initializer) A a = X A (vstr C a) := by
  simp only [Matrix.mul_apply, initializer_eq, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (vstr C a)]; simp
theorem semSandwich {α β : Type} [Fintype α] [Fintype β] (M : Matrix α β ℂ) (ρ : Matrix β β ℂ)
    (A B : α) : (M * ρ * M.conjTranspose) A B = ∑ a, ∑ b, M A a * ρ a b * star (M B b) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
theorem run_eq {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) (x y : Bits o) :
    C.run ρ x y = ∑ A, ∑ B, if (A ∘ C.outputWire = x ∧ B ∘ C.outputWire = y ∧
        ∀ j, j ∉ Set.range C.outputWire → A j = B j) then
      ∑ a, ∑ b, C.operator A (vstr C a) * ρ a b * star (C.operator B (vstr C b)) else 0 := by
  have hσ : C.operator * (C.initializer * ρ * C.initializer.conjTranspose) *
      C.operator.conjTranspose = (C.operator * C.initializer) * ρ *
      (C.operator * C.initializer).conjTranspose := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  unfold Circuit.run
  rw [hσ]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  rw [semSandwich]
  simp only [mul_initializer_apply]
theorem appendBits_left_right {a b : ℕ} (X : Bits (a + b)) :
    appendBits (leftBits X) (rightBits X) = X := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · rw [appendBits_castAdd]; rfl
  · rw [appendBits_natAdd]; rfl
theorem eq_appendBits_iff {a b : ℕ} (X : Bits (a + b)) (x : Bits a) (z : Bits b) :
    X = appendBits x z ↔ leftBits X = x ∧ rightBits X = z := by
  constructor
  · rintro rfl
    exact ⟨funext fun k => appendBits_castAdd x z k, funext fun k => appendBits_natAdd x z k⟩
  · rintro ⟨rfl, rfl⟩; exact (appendBits_left_right X).symm
theorem run_marginalCircuit {i o : ℕ} (C : Circuit i (o + o)) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    (marginalCircuit C).run ρ = firstMarginal (C.run ρ) := by
  ext x y
  simp only [firstMarginal]
  rw [run_eq]
  simp_rw [run_eq]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun A _ => ?_)
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  symm
  set S := ∑ a, ∑ b, C.operator A (vstr C a) * ρ a b * star (C.operator B (vstr C b)) with hS
  have hS' : (∑ a, ∑ b, (marginalCircuit C).operator A (vstr (marginalCircuit C) a) * ρ a b *
      star ((marginalCircuit C).operator B (vstr (marginalCircuit C) b))) = S := rfl
  rw [hS']
  set ow := C.outputWire
  have hl : ∀ X : Bits C.width, X ∘ (marginalCircuit C).outputWire = leftBits (X ∘ ow) := fun X => rfl
  rw [Finset.sum_eq_single (rightBits (A ∘ ow))]
  · congr 1
    apply propext
    rw [eq_appendBits_iff, eq_appendBits_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, ⟨h2, h3⟩, h4⟩
      refine ⟨h1, h2, fun j hj => ?_⟩
      by_cases hjr : j ∈ Set.range ow
      · obtain ⟨J, rfl⟩ := hjr
        revert hj
        refine Fin.addCases (fun k => ?_) (fun k => ?_) J
        · intro hj; exact absurd ⟨k, rfl⟩ hj
        · intro _
          have := congrFun h3 k
          simp only [rightBits, Function.comp_apply] at this
          exact this.symm
      · exact h4 j hjr
    · rintro ⟨h1, h2, h4⟩
      have hR : rightBits (B ∘ ow) = rightBits (A ∘ ow) := by
        funext k
        simp only [rightBits, Function.comp_apply]
        refine (h4 _ ?_).symm
        rintro ⟨m, hm⟩
        have := ow.injective hm
        exact semNatAdd_ne_castAdd o k m this.symm
      refine ⟨⟨h1, rfl⟩, ⟨h2, hR⟩, fun j hj => h4 j ?_⟩
      rintro ⟨m, rfl⟩; exact hj ⟨_, rfl⟩
  · intro z _ hz
    rw [if_neg]
    rintro ⟨h1, -⟩
    rw [eq_appendBits_iff] at h1
    exact hz h1.2.symm
  · simp
def pad {w W' : ℕ} (hW : w ≤ W') (c : Bits w) : Bits W' :=
  Function.extend (Fin.castLEEmb hW) c (fun _ => false)
theorem pad_castLE {w W' : ℕ} (hW : w ≤ W') (c : Bits w) (k : Fin w) :
    pad hW c (Fin.castLE hW k) = c k :=
  (Fin.castLEEmb hW).injective.extend_apply c _ k
theorem pad_off {w W' : ℕ} (hW : w ≤ W') (c : Bits w) (k : Fin W')
    (hk : ∀ m : Fin w, Fin.castLE hW m ≠ k) : pad hW c k = false :=
  semExt_off (Fin.castLEEmb hW) c _ k (by rintro ⟨m, hm⟩; exact hk m hm)
theorem pad_inj {w W' : ℕ} (hW : w ≤ W') {c d : Bits w} (h : pad hW c = pad hW d) : c = d := by
  funext k; rw [← pad_castLE hW c k, ← pad_castLE hW d k, h]
theorem castLE_or {w W' : ℕ} (hW : w ≤ W') (k : Fin W') :
    (∃ m : Fin w, Fin.castLE hW m = k) ∨ ∀ m : Fin w, Fin.castLE hW m ≠ k := by
  by_cases h : ∃ m : Fin w, Fin.castLE hW m = k
  · exact Or.inl h
  · exact Or.inr (fun m hm => h ⟨m, hm⟩)
theorem emb1_apply {w W' : ℕ} (hW : w ≤ W') (k : Fin w) :
    emb1 W' hW k = Fin.castAdd W' (Fin.castLE hW k) := rfl
theorem emb2_apply {w W' : ℕ} (hW : w ≤ W') (k : Fin w) :
    emb2 W' hW k = Fin.natAdd W' (Fin.castLE hW k) := rfl
theorem app_emb1 {w W' : ℕ} (hW : w ≤ W') (P Q : Bits W') (k : Fin w) :
    appendBits P Q (emb1 W' hW k) = P (Fin.castLE hW k) := by
  rw [emb1_apply, appendBits_castAdd]
theorem app_emb2 {w W' : ℕ} (hW : w ≤ W') (P Q : Bits W') (k : Fin w) :
    appendBits P Q (emb2 W' hW k) = Q (Fin.castLE hW k) := by
  rw [emb2_apply, appendBits_natAdd]
theorem app_pad_comp_emb1 {w W' : ℕ} (hW : w ≤ W') (c : Bits w) (Q : Bits W') :
    appendBits (pad hW c) Q ∘ emb1 W' hW = c := by
  funext k; simp only [Function.comp_apply, app_emb1, pad_castLE]
theorem app_pad_comp_emb2 {w W' : ℕ} (hW : w ≤ W') (P : Bits W') (c : Bits w) :
    appendBits P (pad hW c) ∘ emb2 W' hW = c := by
  funext k; simp only [Function.comp_apply, app_emb2, pad_castLE]
theorem castAdd_mem_range_emb1 {w W' : ℕ} (hW : w ≤ W') (k : Fin W') :
    Fin.castAdd W' k ∈ Set.range (emb1 W' hW) ↔ ∃ m : Fin w, Fin.castLE hW m = k := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, Fin.castAdd_inj.1 hm⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, rfl⟩
theorem natAdd_not_mem_range_emb1 {w W' : ℕ} (hW : w ≤ W') (k : Fin W') :
    Fin.natAdd W' k ∉ Set.range (emb1 W' hW) := by
  rintro ⟨m, hm⟩; exact castAdd_ne_natAdd W' _ _ hm
theorem ext_emb1_app_pad {w W' : ℕ} (hW : w ≤ W') (c1 c : Bits w) (Q : Bits W') :
    Function.extend (emb1 W' hW) c1 (appendBits (pad hW c) Q) = appendBits (pad hW c1) Q := by
  symm
  rw [semEq_ext_iff]
  refine ⟨app_pad_comp_emb1 hW c1 Q, fun J hJ => ?_⟩
  revert hJ
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · intro hJ
    rw [castAdd_mem_range_emb1] at hJ
    rw [appendBits_castAdd, appendBits_castAdd, pad_off hW c k (fun m hm => hJ ⟨m, hm⟩),
      pad_off hW c1 k (fun m hm => hJ ⟨m, hm⟩)]
  · intro _
    rw [appendBits_natAdd, appendBits_natAdd]
theorem liftM_pad {w W' : ℕ} (hW : w ≤ W') (U : Matrix (Bits w) (Bits w) ℂ) (A : Bits (W' + W'))
    (c : Bits w) (Q : Bits W') :
    liftM (emb1 W' hW) U A (appendBits (pad hW c) Q) =
      ∑ c1, if A = appendBits (pad hW c1) Q then U c1 c else 0 := by
  have hc : ∀ c1, (A = appendBits (pad hW c1) Q) ↔
      (A ∘ emb1 W' hW = c1 ∧ semAgree (emb1 W' hW) (appendBits (pad hW c) Q) A) := by
    intro c1
    rw [← ext_emb1_app_pad hW c1 c Q, semEq_ext_iff]
  simp only [liftM, app_pad_comp_emb1]
  by_cases hA : semAgree (emb1 W' hW) A (appendBits (pad hW c) Q)
  · rw [if_pos hA]
    rw [Finset.sum_eq_single (A ∘ emb1 W' hW)]
    · rw [if_pos ((hc _).2 ⟨rfl, (semAgree_comm _ _ _).1 hA⟩)]
    · intro c1 _ hne
      rw [if_neg]; intro h; exact hne ((hc c1).1 h).1.symm
    · simp
  · rw [if_neg hA]
    symm; apply Finset.sum_eq_zero
    intro c1 _
    rw [if_neg]; intro h; exact hA ((semAgree_comm _ _ _).1 ((hc c1).1 h).2)
def vstr2 {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) : Bits (W' + W') :=
  appendBits (pad hW (vstr C a)) (fun _ => false)
theorem vstr2_eq {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) :
    vstr2 C W' hW a = Function.extend (⇑(C.inputWire.trans (emb1 W' hW))) a (fun _ => false) := by
  unfold vstr2
  rw [semEq_ext_iff]
  constructor
  · funext m
    show appendBits _ _ (emb1 W' hW (C.inputWire m)) = a m
    rw [app_emb1, pad_castLE]
    exact congrFun (semExt_comp C.inputWire a _) m
  · intro J hJ
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [appendBits_castAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, vstr, semExt_off]
        rintro ⟨m', rfl⟩; exact hJ ⟨m', rfl⟩
      · rw [pad_off hW _ k hk]
    · intro _; rw [appendBits_natAdd]
theorem vstr_meas {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) :
    vstr (measCircuit C W' hW) a = vstr2 C W' hW a := by
  rw [vstr2_eq]; rfl
theorem vstr_double {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (a : Bits i) :
    vstr (doubleCircuit C W' hW) a = vstr2 C W' hW a := by
  rw [vstr2_eq]; rfl
theorem cnAll_app {W' : ℕ} (P : Bits W') :
    cnAll (appendBits P (fun _ => false)) = appendBits P P := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp only [cnAll, appendBits_castAdd, leftBits]
  · simp only [cnAll, appendBits_natAdd, appendBits_castAdd, Bool.false_xor]
theorem swAll_app {W' : ℕ} (P Q : Bits W') : swAll (appendBits P Q) = appendBits Q P := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · simp only [swAll, appendBits_castAdd, rightBits, appendBits_natAdd]
  · simp only [swAll, appendBits_natAdd, leftBits, appendBits_castAdd]
def measOp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    Matrix (Bits (W' + W')) (Bits (W' + W')) ℂ := (measCircuit C W' hW).operator
def doubleOp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    Matrix (Bits (W' + W')) (Bits (W' + W')) ℂ := (doubleCircuit C W' hW).operator
theorem meas_operator {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    measOp C W' hW = liftM (emb1 W' hW) C.operator * permM cnAll := by
  unfold measOp
  rw [circuit_operator_eq]
  show semOp (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW))) = _
  rw [semOp_append, semOp_map_lift, semOp_cnotLayer]; rfl
theorem double_operator {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    doubleOp C W' hW =
      (liftM (emb1 W' hW) C.operator * permM swAll) * (liftM (emb1 W' hW) C.operator * permM cnAll) := by
  unfold doubleOp
  rw [circuit_operator_eq]
  show semOp (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW)) ++ swapLayer W' ++
    C.gates.map (liftGate (emb1 W' hW))) = _
  rw [semOp_append, semOp_append, semOp_append, semOp_map_lift, semOp_cnotLayer, semOp_swapLayer,
    ← circuit_operator_eq]
  simp only [Matrix.mul_assoc]
theorem meas_entry {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (A : Bits (measCircuit C W' hW).width) (a : Bits i) :
    (measCircuit C W' hW).operator A (vstr (measCircuit C W' hW) a) =
      measOp C W' hW A (vstr2 C W' hW a) := by
  rw [vstr_meas]; rfl
theorem double_entry {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (A : Bits (doubleCircuit C W' hW).width) (a : Bits i) :
    (doubleCircuit C W' hW).operator A (vstr (doubleCircuit C W' hW) a) =
      doubleOp C W' hW A (vstr2 C W' hW a) := by
  rw [vstr_double]; rfl
theorem psi_meas {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (A : Bits (W' + W'))
    (a : Bits i) :
    measOp C W' hW A (vstr2 C W' hW a) =
      ∑ c1, if A = appendBits (pad hW c1) (pad hW (vstr C a)) then C.operator c1 (vstr C a) else 0 := by
  rw [meas_operator, mul_permM_apply, vstr2, cnAll_app, liftM_pad]
theorem psi_double {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (A : Bits (W' + W'))
    (a : Bits i) :
    doubleOp C W' hW A (vstr2 C W' hW a) =
      ∑ q : Bits C.width × Bits C.width,
        if A = appendBits (pad hW q.1) (pad hW q.2) then
          C.operator q.1 (vstr C a) * C.operator q.2 (vstr C a) else 0 := by
  rw [double_operator, Matrix.mul_apply]
  simp only [mul_permM_apply, vstr2, cnAll_app, liftM_pad, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [swAll_app, liftM_pad, Finset.sum_mul, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
theorem semSum4 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ A, ∑ B, ∑ a, ∑ b, f A B a b) = ∑ a, ∑ b, ∑ A, ∑ B, f A B a b := by
  calc (∑ A, ∑ B, ∑ a, ∑ b, f A B a b) = ∑ A, ∑ a, ∑ B, ∑ b, f A B a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ A, ∑ a, ∑ b, ∑ B, f A B a b :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = ∑ a, ∑ A, ∑ b, ∑ B, f A B a b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ A, ∑ B, f A B a b := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
theorem semSumInd {κ : Type} [Fintype κ] {W : ℕ} (P : κ → Bits W) (h : κ → ℂ) (g : Bits W → ℂ) :
    (∑ A, (∑ q, if A = P q then h q else 0) * g A) = ∑ q, h q * g (P q) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq']
theorem semSumIndStar {κ : Type} [Fintype κ] {W : ℕ} (P : κ → Bits W) (h : κ → ℂ)
    (g : Bits W → ℂ) :
    (∑ B, star (∑ q, if B = P q then h q else 0) * g B) = ∑ q, star (h q) * g (P q) := by
  have : ∀ B, star (∑ q, if B = P q then h q else 0) = ∑ q, if B = P q then star (h q) else 0 := by
    intro B; rw [star_sum]; refine Finset.sum_congr rfl (fun q _ => ?_); split_ifs <;> simp
  simp_rw [this]
  exact semSumInd P (fun q => star (h q)) g
theorem semIteSum2 {α β : Type} [Fintype α] [Fintype β] (c : Prop) [Decidable c] (X : α → β → ℂ) :
    (if c then ∑ a, ∑ b, X a b else 0) = ∑ a, ∑ b, if c then X a b else 0 := by
  split_ifs <;> simp
theorem ketbra_basis_collapse {α : Type} [Fintype α] [DecidableEq α] (a : α) (f g : α → ℂ) :
    (∑ a', ∑ b', f a' * ketbra (basisVector a) a' b' * g b') = f a * g a := by
  simp only [ketbra, basisVector]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp
theorem appendBits_eq_iff' {a b : ℕ} (u : Bits a) (v : Bits b) (X : Bits (a + b)) :
    appendBits u v = X ↔ u = leftBits X ∧ v = rightBits X := by
  rw [eq_comm, eq_appendBits_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1.symm, h2.symm⟩
theorem vstr_inj {i o : ℕ} (C : Circuit i o) {a b : Bits i} (h : vstr C a = vstr C b) : a = b := by
  have ha := semExt_comp C.inputWire a (fun _ => false)
  have hb := semExt_comp C.inputWire b (fun _ => false)
  unfold vstr at h
  rw [← ha, ← hb, h]
theorem meas_out_comp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (c : Bits C.width)
    (Q : Bits W') :
    appendBits (pad hW c) Q ∘ (C.outputWire.trans (emb1 W' hW)) = c ∘ C.outputWire := by
  funext j
  show appendBits _ _ (emb1 W' hW (C.outputWire j)) = _
  rw [app_emb1, pad_castLE]; rfl
theorem meas_agree {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (c d u u' : Bits C.width) :
    (∀ J, J ∉ Set.range (C.outputWire.trans (emb1 W' hW)) →
        appendBits (pad hW c) (pad hW u) J = appendBits (pad hW d) (pad hW u') J) ↔
      ((∀ k, k ∉ Set.range C.outputWire → c k = d k) ∧ u = u') := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h (emb1 W' hW k) (by
        rintro ⟨m, hm⟩
        exact hk ⟨m, (emb1 W' hW).injective hm⟩)
      rwa [app_emb1, app_emb1, pad_castLE, pad_castLE] at this
    · apply pad_inj hW
      funext k
      have := h (Fin.natAdd W' k) (by
        rintro ⟨m, hm⟩; exact castAdd_ne_natAdd W' _ _ hm)
      rwa [appendBits_natAdd, appendBits_natAdd] at this
  · rintro ⟨h1, rfl⟩ J hJ
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [appendBits_castAdd, appendBits_castAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, pad_castLE]
        exact h1 m (by rintro ⟨j, rfl⟩; exact hJ ⟨j, rfl⟩)
      · rw [pad_off hW _ k hk, pad_off hW _ k hk]
    · intro _; rw [appendBits_natAdd, appendBits_natAdd]
theorem double_out_comp {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (c1 c2 : Bits C.width) :
    appendBits (pad hW c1) (pad hW c2) ∘ doubleOut C W' hW =
      appendBits (c2 ∘ C.outputWire) (c1 ∘ C.outputWire) := by
  funext J
  refine Fin.addCases (fun k => ?_) (fun k => ?_) J
  · rw [Function.comp_apply, appendBits_castAdd]
    show appendBits _ _ (Fin.append _ _ (Fin.castAdd o k)) = _
    rw [Fin.append_left, app_emb2, pad_castLE]; rfl
  · rw [Function.comp_apply, appendBits_natAdd]
    show appendBits _ _ (Fin.append _ _ (Fin.natAdd o k)) = _
    rw [Fin.append_right, app_emb1, pad_castLE]; rfl
theorem doubleOut_castAdd {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (k : Fin o) :
    doubleOut C W' hW (Fin.castAdd o k) = emb2 W' hW (C.outputWire k) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j)) (Fin.castAdd o k) = _
  exact Fin.append_left _ _ k
theorem doubleOut_natAdd {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (k : Fin o) :
    doubleOut C W' hW (Fin.natAdd o k) = emb1 W' hW (C.outputWire k) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j)) (Fin.natAdd o k) = _
  exact Fin.append_right _ _ k
theorem emb1_mem_doubleOut {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (m : Fin C.width) :
    emb1 W' hW m ∈ Set.range (doubleOut C W' hW) ↔ m ∈ Set.range C.outputWire := by
  constructor
  · rintro ⟨J, hJ⟩
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [doubleOut_castAdd] at hJ
      exact absurd hJ.symm (castAdd_ne_natAdd W' _ _)
    · intro hJ
      rw [doubleOut_natAdd] at hJ
      exact ⟨k, (emb1 W' hW).injective hJ⟩
  · rintro ⟨k, rfl⟩
    refine ⟨Fin.natAdd o k, ?_⟩
    rw [doubleOut_natAdd]
theorem emb2_mem_doubleOut {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (m : Fin C.width) :
    emb2 W' hW m ∈ Set.range (doubleOut C W' hW) ↔ m ∈ Set.range C.outputWire := by
  constructor
  · rintro ⟨J, hJ⟩
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [doubleOut_castAdd] at hJ
      exact ⟨k, (emb2 W' hW).injective hJ⟩
    · intro hJ
      rw [doubleOut_natAdd] at hJ
      exact absurd hJ (castAdd_ne_natAdd W' _ _)
  · rintro ⟨k, rfl⟩
    refine ⟨Fin.castAdd o k, ?_⟩
    rw [doubleOut_castAdd]
theorem double_agree {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (c1 c2 d1 d2 : Bits C.width) :
    (∀ J, J ∉ Set.range (doubleOut C W' hW) →
        appendBits (pad hW c1) (pad hW c2) J = appendBits (pad hW d1) (pad hW d2) J) ↔
      ((∀ k, k ∉ Set.range C.outputWire → c1 k = d1 k) ∧
        (∀ k, k ∉ Set.range C.outputWire → c2 k = d2 k)) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have := h (emb1 W' hW k) (by rw [emb1_mem_doubleOut]; exact hk)
      rwa [app_emb1, app_emb1, pad_castLE, pad_castLE] at this
    · have := h (emb2 W' hW k) (by rw [emb2_mem_doubleOut]; exact hk)
      rwa [app_emb2, app_emb2, pad_castLE, pad_castLE] at this
  · rintro ⟨h1, h2⟩ J hJ
    revert hJ
    refine Fin.addCases (fun k => ?_) (fun k => ?_) J
    · intro hJ
      rw [appendBits_castAdd, appendBits_castAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, pad_castLE]
        exact h1 m (fun hm => hJ ((emb1_mem_doubleOut C W' hW m).2 hm))
      · rw [pad_off hW _ k hk, pad_off hW _ k hk]
    · intro hJ
      rw [appendBits_natAdd, appendBits_natAdd]
      rcases castLE_or hW k with ⟨m, rfl⟩ | hk
      · rw [pad_castLE, pad_castLE]
        exact h2 m (fun hm => hJ ((emb2_mem_doubleOut C W' hW m).2 hm))
      · rw [pad_off hW _ k hk, pad_off hW _ k hk]
theorem semSumG {κ κ' : Type} [Fintype κ] [Fintype κ'] {W : ℕ} (P : κ → Bits W) (P' : κ' → Bits W)
    (h : κ → ℂ) (h' : κ' → ℂ) (G : Bits W → Bits W → ℂ) :
    (∑ A, ∑ B, (∑ c, if A = P c then h c else 0) * G A B *
        star (∑ d, if B = P' d then h' d else 0)) =
      ∑ c, ∑ d, h c * G (P c) (P' d) * star (h' d) := by
  calc (∑ A, ∑ B, (∑ c, if A = P c then h c else 0) * G A B *
        star (∑ d, if B = P' d then h' d else 0))
        = ∑ A, (∑ c, if A = P c then h c else 0) *
            ∑ B, star (∑ d, if B = P' d then h' d else 0) * G A B := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun B _ => by ring)
    _ = ∑ A, (∑ c, if A = P c then h c else 0) * ∑ d, star (h' d) * G A (P' d) := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [semSumIndStar P' h' (G A)]
    _ = ∑ c, h c * ∑ d, star (h' d) * G (P c) (P' d) :=
          semSumInd P h (fun A => ∑ d, star (h' d) * G A (P' d))
    _ = ∑ c, ∑ d, h c * G (P c) (P' d) * star (h' d) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun d _ => by ring)
theorem semSumIte {κ κ' : Type} [Fintype κ] [Fintype κ'] {W : ℕ} (P : κ → Bits W)
    (P' : κ' → Bits W) (h : κ → ℂ) (h' : κ' → ℂ) (R : Bits W → Bits W → Prop)
    [∀ A B, Decidable (R A B)] (r : ℂ) :
    (∑ A, ∑ B, if R A B then (∑ c, if A = P c then h c else 0) * r *
        star (∑ d, if B = P' d then h' d else 0) else 0) =
      ∑ c, ∑ d, if R (P c) (P' d) then h c * r * star (h' d) else 0 := by
  have e1 : ∀ A B, (if R A B then (∑ c, if A = P c then h c else 0) * r *
        star (∑ d, if B = P' d then h' d else 0) else 0) =
      (∑ c, if A = P c then h c else 0) * (if R A B then r else 0) *
        star (∑ d, if B = P' d then h' d else 0) := by
    intro A B; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => e1 A B))]
  rw [semSumG P P' h h' (fun A B => if R A B then r else 0)]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  split_ifs <;> simp
theorem semSumIte1 {κ κ' : Type} [Fintype κ] [Fintype κ'] {W : ℕ} (P : κ → Bits W)
    (P' : κ' → Bits W) (h : κ → ℂ) (h' : κ' → ℂ) (R : Bits W → Bits W → Prop)
    [∀ A B, Decidable (R A B)] :
    (∑ A, ∑ B, if R A B then (∑ c, if A = P c then h c else 0) *
        star (∑ d, if B = P' d then h' d else 0) else 0) =
      ∑ c, ∑ d, if R (P c) (P' d) then h c * star (h' d) else 0 := by
  have := semSumIte P P' h h' R 1
  simp only [mul_one] at this
  exact this
theorem semSum4' {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ c, ∑ d, f a b c d := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
theorem semIteMulIte (P Q : Prop) [Decidable P] [Decidable Q] (X Y : ℂ) :
    (if P then X else 0) * (if Q then Y else 0) = if P ∧ Q then X * Y else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
theorem semIteCongr (P Q : Prop) [Decidable P] [Decidable Q] (X Y : ℂ) (hPQ : P ↔ Q)
    (hXY : X = Y) : (if P then X else 0) = if Q then Y else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (hPQ.1 hP), hXY]
  · rw [if_neg hP, if_neg (fun hQ => hP (hPQ.2 hQ))]
theorem meas_run_formula {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (ρ : Matrix (Bits i) (Bits i) ℂ) (x y : Bits o) :
    (measCircuit C W' hW).run ρ x y = ∑ A : Bits (W' + W'), ∑ B : Bits (W' + W'),
      if (A ∘ (C.outputWire.trans (emb1 W' hW)) = x ∧ B ∘ (C.outputWire.trans (emb1 W' hW)) = y ∧
        ∀ j, j ∉ Set.range (C.outputWire.trans (emb1 W' hW)) → A j = B j) then
      ∑ a, ∑ b, measOp C W' hW A (vstr2 C W' hW a) * ρ a b *
        star (measOp C W' hW B (vstr2 C W' hW b)) else 0 := by
  rw [run_eq]
  simp only [meas_entry]
  rfl
theorem double_run_formula {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (ρ : Matrix (Bits i) (Bits i) ℂ) (x y : Bits (o + o)) :
    (doubleCircuit C W' hW).run ρ x y = ∑ A : Bits (W' + W'), ∑ B : Bits (W' + W'),
      if (A ∘ (doubleOut C W' hW) = x ∧ B ∘ (doubleOut C W' hW) = y ∧
        ∀ j, j ∉ Set.range (doubleOut C W' hW) → A j = B j) then
      ∑ a, ∑ b, doubleOp C W' hW A (vstr2 C W' hW a) * ρ a b *
        star (doubleOp C W' hW B (vstr2 C W' hW b)) else 0 := by
  rw [run_eq]
  simp only [double_entry]
  rfl
theorem run_basis {i o : ℕ} (C : Circuit i o) (a : Bits i) (x y : Bits o) :
    C.run (ketbra (basisVector a)) x y = ∑ A, ∑ B, if (A ∘ C.outputWire = x ∧
        B ∘ C.outputWire = y ∧ ∀ j, j ∉ Set.range C.outputWire → A j = B j) then
      C.operator A (vstr C a) * star (C.operator B (vstr C a)) else 0 := by
  rw [run_eq]
  refine Finset.sum_congr rfl (fun A _ => Finset.sum_congr rfl (fun B _ => ?_))
  split_ifs
  · exact ketbra_basis_collapse a (fun a' => C.operator A (vstr C a'))
      (fun b' => star (C.operator B (vstr C b')))
  · rfl
theorem run_measCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (ρ : Matrix (Bits i) (Bits i) ℂ) :
    (measCircuit C W' hW).run ρ = C.run (dephase ρ) := by
  ext x y
  rw [meas_run_formula, run_eq]
  simp only [semIteSum2]
  refine (semSum4 _).trans (Eq.trans ?_ (semSum4 _).symm)
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  simp only [psi_meas]
  rw [semSumIte]
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
  have hv : vstr C a = vstr C b ↔ a = b := ⟨vstr_inj C, congrArg _⟩
  simp only [dephase, meas_out_comp, meas_agree, hv]
  split_ifs <;> first | (exfalso; tauto) | (subst_vars; rfl) | simp
theorem run_doubleCircuit {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W')
    (a : Bits i) :
    (doubleCircuit C W' hW).run (ketbra (basisVector a)) =
      kronSplit (C.run (ketbra (basisVector a))) (C.run (ketbra (basisVector a))) := by
  ext x y
  rw [double_run_formula]
  have hc : ∀ A B : Bits (W' + W'), (∑ a', ∑ b', doubleOp C W' hW A (vstr2 C W' hW a') *
      ketbra (basisVector a) a' b' * star (doubleOp C W' hW B (vstr2 C W' hW b'))) =
      doubleOp C W' hW A (vstr2 C W' hW a) * star (doubleOp C W' hW B (vstr2 C W' hW a)) :=
    fun A B => ketbra_basis_collapse a (fun a' => doubleOp C W' hW A (vstr2 C W' hW a'))
      (fun b' => star (doubleOp C W' hW B (vstr2 C W' hW b')))
  simp only [hc]
  simp only [psi_double]
  rw [semSumIte1]
  simp only [kronSplit, run_basis, Finset.sum_mul_sum, Fintype.sum_prod_type]
  rw [semSum4']
  refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ =>
    Finset.sum_congr rfl (fun v1 _ => Finset.sum_congr rfl (fun v2 _ => ?_))))
  simp only [double_out_comp, appendBits_eq_iff', double_agree]
  rw [semIteMulIte]
  apply semIteCongr
  · tauto
  · simp only [star_mul']; ring
end QC
end InvariantMoneySecurity.Decomposition
set_option autoImplicit false
noncomputable section
namespace InvariantMoneySecurity.Decomposition
namespace QC
def gateBlocks (g : ℕ × List ℕ) : List ℕ :=
  (g.1 + 1 + (g.2.map (· + 1)).sum) :: g.1 :: g.2
def natSeq (s : CircuitShape) : List ℕ :=
  [s.1, s.2.1, s.2.2.1] ++ s.2.2.2.1 ++ s.2.2.2.2.1 ++ [s.2.2.2.2.2.length] ++
    s.2.2.2.2.2.flatMap gateBlocks
def ser (s : CircuitShape) : List Bool := (natSeq s).flatMap codeNat
def ShapeWF (s : CircuitShape) : Prop :=
  s.2.2.2.1.length = s.1 ∧ s.2.2.2.2.1.length = s.2.1 ∧ ∀ g ∈ s.2.2.2.2.2, g.2.length = g.1
def blocksAux : ℕ → List Bool → List ℕ
  | _, [] => []
  | c, true :: bs => blocksAux (c + 1) bs
  | c, false :: bs => c :: blocksAux 0 bs
def blocks (bs : List Bool) : List ℕ := blocksAux 0 bs
end QC
end InvariantMoneySecurity.Decomposition
set_option autoImplicit false
noncomputable section
namespace InvariantMoneySecurity.Decomposition
namespace QC
open Turing.MultiTapeTM
theorem tma_readNat_code (n : ℕ) (t : List Bool) : readNat (codeNat n ++ t) = some (n, t) := by
  induction n with
  | zero => simp [codeNat, readNat]
  | succ n ih =>
    simp only [codeNat, List.append_assoc, List.singleton_append] at ih ⊢
    simp [List.replicate_succ, readNat, ih]
theorem tma_readNat_eq {bs : List Bool} {n : ℕ} {t : List Bool} (h : readNat bs = some (n, t)) :
    bs = codeNat n ++ t := by
  induction bs generalizing n with
  | nil => simp [readNat] at h
  | cons b bs ih =>
    cases b with
    | false => simp [readNat] at h; obtain ⟨rfl, rfl⟩ := h; simp [codeNat]
    | true =>
      simp only [readNat] at h
      cases hr : readNat bs with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨m, t'⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih hr]; simp [codeNat, List.replicate_succ]
theorem tma_readNats_code (L : List ℕ) (t : List Bool) :
    readNats L.length (L.flatMap codeNat ++ t) = some (L, t) := by
  induction L with
  | nil => simp [readNats]
  | cons a L ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readNats]
    simp [tma_readNat_code, ih]
theorem tma_readNats_eq {k : ℕ} {bs : List Bool} {L : List ℕ} {t : List Bool}
    (h : readNats k bs = some (L, t)) : bs = L.flatMap codeNat ++ t ∧ L.length = k := by
  induction k generalizing bs L with
  | zero => simp [readNats] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ k ih =>
    simp only [readNats] at h
    cases h1 : readNat bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨a, t1⟩ := p
      cases h2 : readNats k t1 with
      | none => simp [h1, h2] at h
      | some q =>
        obtain ⟨L', t2⟩ := q
        simp [h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e, hl⟩ := ih h2
        rw [tma_readNat_eq h1, e]; simp [hl]
theorem tma_len_flat (L : List ℕ) : (L.flatMap codeNat).length = (L.map (· + 1)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [codeNat, ih]; omega
theorem tma_readBits_code (f t : List Bool) :
    readBits (codeNat f.length ++ f ++ t) = some (f, t) := by
  simp [readBits, List.append_assoc, tma_readNat_code]
theorem tma_readBits_eq {bs f t : List Bool} (h : readBits bs = some (f, t)) :
    bs = codeNat f.length ++ f ++ t := by
  simp only [readBits] at h
  cases h1 : readNat bs with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨k, tl⟩ := p
    simp only [h1] at h
    by_cases hk : k ≤ tl.length
    · simp [hk] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [tma_readNat_eq h1]
      simp [List.length_take, Nat.min_eq_left hk, List.append_assoc]
    · simp [hk] at h
theorem tma_gate_flat (g : ℕ × List ℕ) :
    (gateBlocks g).flatMap codeNat =
      codeNat (codeNat g.1 ++ g.2.flatMap codeNat).length ++ (codeNat g.1 ++ g.2.flatMap codeNat) := by
  obtain ⟨a, js⟩ := g
  simp only [gateBlocks, List.flatMap_cons, List.length_append, tma_len_flat]
  simp [codeNat]
theorem tma_readGates_code (gs : List (ℕ × List ℕ)) (hwf : ∀ g ∈ gs, g.2.length = g.1)
    (t : List Bool) :
    readGates gs.length ((gs.flatMap gateBlocks).flatMap codeNat ++ t) = some (gs, t) := by
  induction gs with
  | nil => simp [readGates]
  | cons g gs ih =>
    obtain ⟨a, js⟩ := g
    have hj : js.length = a := hwf (a, js) List.mem_cons_self
    have ih' := ih (fun g hg => hwf g (List.mem_cons_of_mem _ hg))
    simp only [List.flatMap_cons, List.flatMap_append, List.length_cons, List.append_assoc]
    rw [tma_gate_flat]
    simp only [List.append_assoc, readGates]
    have hb := tma_readBits_code (codeNat a ++ js.flatMap codeNat)
      ((gs.flatMap gateBlocks).flatMap codeNat ++ t)
    simp only [List.append_assoc] at hb
    rw [hb]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [tma_readNat_code]
    simp only [Option.bind_some]
    have := tma_readNats_code js []
    rw [hj, List.append_nil] at this
    rw [this]
    simp [ih']
theorem tma_readGates_eq {k : ℕ} {bs : List Bool} {gs : List (ℕ × List ℕ)} {t : List Bool}
    (h : readGates k bs = some (gs, t)) :
    bs = (gs.flatMap gateBlocks).flatMap codeNat ++ t ∧ gs.length = k ∧
      ∀ g ∈ gs, g.2.length = g.1 := by
  induction k generalizing bs gs with
  | zero => simp [readGates] at h; obtain ⟨rfl, rfl⟩ := h; simp
  | succ k ih =>
    simp only [readGates] at h
    cases h1 : readBits bs with
    | none => simp [h1] at h
    | some p =>
      obtain ⟨fld, tl⟩ := p
      cases h2 : readNat fld with
      | none => simp [h1, h2] at h
      | some q =>
        obtain ⟨a, w⟩ := q
        cases h3 : readNats a w with
        | none => simp [h1, h2, h3] at h
        | some r =>
          obtain ⟨js, rest⟩ := r
          by_cases hr : rest = []
          · subst hr
            cases h4 : readGates k tl with
            | none => simp [h1, h2, h3, h4] at h
            | some u =>
              obtain ⟨gs', fin⟩ := u
              simp [h1, h2, h3, h4] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨e4, l4, w4⟩ := ih h4
              obtain ⟨e3, l3⟩ := tma_readNats_eq h3
              have e2 := tma_readNat_eq h2
              have e1 := tma_readBits_eq h1
              refine ⟨?_, by simp [l4], ?_⟩
              · rw [e1, e4, e2, e3]
                simp only [List.flatMap_cons, List.flatMap_append, List.append_nil]
                rw [tma_gate_flat]; simp [List.append_assoc]
              · intro g hg
                simp at hg
                rcases hg with rfl | hg
                · simpa using l3
                · exact w4 g hg
          · simp [h1, h2, h3, hr] at h
theorem tma_ser_eq (i o w : ℕ) (iw ow : List ℕ) (gs : List (ℕ × List ℕ)) :
    ser (i, o, w, iw, ow, gs) = codeNat i ++ (codeNat o ++ (codeNat w ++ (iw.flatMap codeNat ++
      (ow.flatMap codeNat ++ (codeNat gs.length ++ ((gs.flatMap gateBlocks).flatMap codeNat ++ [])))))) := by
  simp [ser, natSeq, List.flatMap_append, List.append_assoc]
theorem readCircuit_ser (s : CircuitShape) (hs : ShapeWF s) : readCircuit (ser s) = some s := by
  obtain ⟨i, o, w, iw, ow, gs⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  simp only at h1 h2 h3
  rw [tma_ser_eq]
  simp only [readCircuit]
  simp only [tma_readNat_code, Option.bind_eq_bind, Option.bind_some]
  rw [← h1, tma_readNats_code]; simp only [Option.bind_some]
  rw [← h2, tma_readNats_code]; simp only [Option.bind_some]
  rw [tma_readNat_code]; simp only [Option.bind_some]
  rw [tma_readGates_code gs h3]
  simp [h1, h2]
theorem readCircuit_eq_some {bs : List Bool} {s : CircuitShape}
    (h : readCircuit bs = some s) : bs = ser s ∧ ShapeWF s := by
  simp only [readCircuit] at h
  cases e1 : readNat bs with
  | none => simp [e1] at h
  | some p1 =>
  obtain ⟨i, s1⟩ := p1
  cases e2 : readNat s1 with
  | none => simp [e1, e2] at h
  | some p2 =>
  obtain ⟨o, s2⟩ := p2
  cases e3 : readNat s2 with
  | none => simp [e1, e2, e3] at h
  | some p3 =>
  obtain ⟨w, s3⟩ := p3
  cases e4 : readNats i s3 with
  | none => simp [e1, e2, e3, e4] at h
  | some p4 =>
  obtain ⟨iw, s4⟩ := p4
  cases e5 : readNats o s4 with
  | none => simp [e1, e2, e3, e4, e5] at h
  | some p5 =>
  obtain ⟨ow, s5⟩ := p5
  cases e6 : readNat s5 with
  | none => simp [e1, e2, e3, e4, e5, e6] at h
  | some p6 =>
  obtain ⟨k, s6⟩ := p6
  cases e7 : readGates k s6 with
  | none => simp [e1, e2, e3, e4, e5, e6, e7] at h
  | some p7 =>
  obtain ⟨gs, s7⟩ := p7
  by_cases h7 : s7 = []
  · subst h7
    simp [e1, e2, e3, e4, e5, e6, e7] at h
    subst h
    obtain ⟨f7, l7, w7⟩ := tma_readGates_eq e7
    obtain ⟨f5, l5⟩ := tma_readNats_eq e5
    obtain ⟨f4, l4⟩ := tma_readNats_eq e4
    refine ⟨?_, l4, l5, w7⟩
    rw [tma_ser_eq, tma_readNat_eq e1, tma_readNat_eq e2, tma_readNat_eq e3, f4, f5,
      tma_readNat_eq e6, f7, l7]
  · simp [e1, e2, e3, e4, e5, e6, e7, h7] at h
theorem shape_wf {i o : ℕ} (C : Circuit i o) : ShapeWF C.shape := by
  refine ⟨by simp [Circuit.shape], by simp [Circuit.shape], ?_⟩
  intro g hg
  simp [Circuit.shape] at hg
  obtain ⟨a, _, rfl⟩ := hg
  simp
theorem tma_blocksAux_code (c : ℕ) (m : ℕ) (rest : List Bool) :
    blocksAux c (codeNat m ++ rest) = (c + m) :: blocksAux 0 rest := by
  induction m generalizing c with
  | zero => simp [codeNat, blocksAux]
  | succ m ih =>
    have := ih (c + 1)
    simp only [codeNat, List.append_assoc, List.singleton_append] at this ⊢
    simp only [List.replicate_succ, List.cons_append, blocksAux]
    rw [this]; congr 1; omega
theorem blocks_flatMap_codeNat (L : List ℕ) (rest : List Bool) :
    blocks (L.flatMap codeNat ++ rest) = L ++ blocks rest := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [blocks] at ih ⊢
    simp only [List.flatMap_cons, List.append_assoc, tma_blocksAux_code, zero_add, ih,
      List.cons_append]
theorem tma_ptc_of_plain {f : List Bool → List Bool} (h : ComputableInPolyTime f encBits encBits) :
    QAlgorithms.Complexity.PolyTimeComputable f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2 h
theorem tma_ptc_comp {f g : List Bool → List Bool} (hf : QAlgorithms.Complexity.PolyTimeComputable f)
    (hg : QAlgorithms.Complexity.PolyTimeComputable g) :
    QAlgorithms.Complexity.PolyTimeComputable (fun x => g (f x)) := by
  obtain ⟨a⟩ := hf; obtain ⟨b⟩ := hg
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime a b
theorem tma_ptc_tee {f : List Bool → List Bool} (hf : QAlgorithms.Complexity.PolyTimeComputable f) :
    QAlgorithms.Complexity.PolyTimeComputable (fun x => x ++ f x) := by
  obtain ⟨a⟩ := hf
  obtain ⟨T⟩ := Turing.TM2ComputableInPolyTime.tee a
  exact ⟨{ toTM2ComputableAux := T.toTM2ComputableAux, time := T.time, outputsFun := T.outputsFun }⟩
def tma_hmap (b : Bool) : List Bool := if b then [true, true] else [false]
theorem tma_enc_blocksAux (c : ℕ) (bs : List Bool) :
    encList encUnary (blocksAux c (bs ++ [false])) =
      (List.replicate c true ++ bs ++ [false]).flatMap tma_hmap := by
  induction bs generalizing c with
  | nil =>
    simp [blocksAux, frame]
    induction c with
    | zero => simp [tma_hmap]
    | succ c ih => simp [List.replicate_succ, tma_hmap, ih]
  | cons b bs ih =>
    cases b with
    | true =>
      simp only [List.cons_append, blocksAux]
      rw [ih (c + 1)]
      simp [List.replicate_succ', List.append_assoc]
    | false =>
      simp only [List.cons_append, blocksAux, encList_cons]
      rw [ih 0]
      simp [frame, List.append_assoc, tma_hmap]
      induction c with
      | zero => simp
      | succ c ih2 => simp [List.replicate_succ, tma_hmap, ih2]
theorem tma_hmap_pt : ComputableTidilyInPolyTime (fun bs : List Bool => (bs ++ [false]).flatMap tma_hmap)
    encBits encBits := by
  have hl : ComputableTidilyInPolyTime (fun bs : List Bool => bs ++ [false]) encBits
      (encList encBool) := ComputableTidilyInPolyTime.bitsToList.comp (by fun_prop)
  have hf : ComputableTidilyInPolyTime (fun p : List Bool × Bool => tma_hmap p.2)
      (encPair encBits encBool) encBits :=
    (ComputableTidilyInPolyTime.of_finite tma_hmap).comp (ComputableTidilyInPolyTime.snd _ _)
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput hl hf
theorem tma_blocks_pt : ComputableTidilyInPolyTime (fun bs : List Bool => blocks (bs ++ [false]))
    encBits (encList encUnary) :=
  ComputableTidilyInPolyTime.append tma_hmap_pt (ComputableTidilyInPolyTime.const ([] : List Bool))
    (enc₂ := encBits) (fun bs => by simp [blocks, tma_enc_blocksAux])
theorem tma_idx_pt : ComputableTidilyInPolyTime (fun y : List Bool => y.idxOf false) encBits encUnary :=
  ComputableTidilyInPolyTime.idxOfWithInput (encA := encBool) ComputableTidilyInPolyTime.bitsToList
    (ComputableTidilyInPolyTime.const false)
theorem tma_ser_pt : ComputableTidilyInPolyTime (fun L : List ℕ => L.flatMap codeNat)
    (encList encUnary) encBits := by
  have hf : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => codeNat p.2)
      (encPair (encList encUnary) encUnary) encBits := by
    unfold codeNat; fun_prop
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput ComputableTidilyInPolyTime.id' hf
theorem tma_drop_pt {g : List Bool → ℕ} (hg : ComputableTidilyInPolyTime g encBits encUnary) :
    ComputableTidilyInPolyTime (fun y : List Bool => y.drop (g y)) encBits encBits :=
  ComputableTidilyInPolyTime.bitsDropWithInput ComputableTidilyInPolyTime.id' hg
theorem tma_succ_pt {g : List Bool → ℕ} (hg : ComputableTidilyInPolyTime g encBits encUnary) (k : ℕ) :
    ComputableTidilyInPolyTime (fun y => g y + k) encBits encUnary := by
  fun_prop
def tma_K (G : ℕ × List ℕ → List ℕ) (y : List Bool) : List Bool :=
  (G (y.idxOf false, blocks (unframe (y.drop (y.idxOf false + 1)) ++ [false]))).flatMap codeNat
theorem tma_K_pt (G : ℕ × List ℕ → List ℕ)
    (hG : ComputableInPolyTime G (encPair encUnary (encList encUnary)) (encList encUnary)) :
    ComputableTidilyInPolyTime (tma_K G) encBits encBits := by
  have h1 := tma_drop_pt (tma_succ_pt tma_idx_pt 1)
  have h2 := ComputableTidilyInPolyTime.unframe.comp h1
  have h3 := tma_blocks_pt.comp h2
  have h4 := tma_idx_pt.prod h3
  have h5 := hG.tidy.comp h4
  exact tma_ser_pt.comp h5
theorem tma_unframe_frame_append (w v : List Bool) : unframe (frame w ++ v) = w := by
  induction w with
  | nil => cases v <;> simp [frame, unframe]
  | cons b w ih => simp [frame, unframe] at ih ⊢; exact ih
theorem tma_frame_ptc {f : List Bool → List Bool} (hf : QAlgorithms.Complexity.PolyTimeComputable f) :
    QAlgorithms.Complexity.PolyTimeComputable (fun x => x ++ frame (f x)) := by
  apply tma_ptc_tee (f := fun x => frame (f x))
  apply tma_ptc_comp hf
  exact tma_ptc_of_plain (ComputableInPolyTime.of_tidy (ComputableTidilyInPolyTime.bitsFrame encBits))
theorem tma_idx_codeNat (n : ℕ) (v : List Bool) : (codeNat n ++ v).idxOf false = n := by
  simp only [codeNat, List.append_assoc, List.singleton_append]
  exact List.idxOf_false_replicate_append n v
theorem ptc_uniform_transform (f : List Bool → List Bool)
    (hf : QAlgorithms.Complexity.PolyTimeComputable f)
    (G : ℕ × List ℕ → List ℕ)
    (hG : ComputableInPolyTime G (encPair encUnary (encList encUnary)) (encList encUnary)) :
    ∃ F : List Bool → List Bool, QAlgorithms.Complexity.PolyTimeComputable F ∧
      ∀ n, F (codeNat n) = (G (n, blocks (f (codeNat n) ++ [false]))).flatMap codeNat := by
  refine ⟨fun x => tma_K G (x ++ frame (f x)), ?_, ?_⟩
  · exact tma_ptc_comp (tma_frame_ptc hf) (tma_ptc_of_plain (ComputableInPolyTime.of_tidy (tma_K_pt G hG)))
  · intro n
    simp only [tma_K, tma_idx_codeNat]
    have : List.drop (n + 1) (codeNat n ++ frame (f (codeNat n))) = frame (f (codeNat n)) := by
      have h := List.drop_left (l₁ := codeNat n) (l₂ := frame (f (codeNat n)))
      rwa [show (codeNat n).length = n + 1 by simp [codeNat]] at h
    rw [this]
    have h2 := tma_unframe_frame_append (f (codeNat n)) []
    rw [List.append_nil] at h2
    rw [h2]
def tma_N2 (y : List Bool) : ℕ := (y.drop (y.idxOf false + 1)).idxOf false
def tma_K2 (H : (ℕ × ℕ) × List Bool → List Bool) (y : List Bool) : List Bool :=
  H ((y.idxOf false, tma_N2 y), unframe (y.drop (y.idxOf false + tma_N2 y + 2)))
theorem tma_K2_pt (H : (ℕ × ℕ) × List Bool → List Bool)
    (hH : ComputableInPolyTime H (encPair (encPair encUnary encUnary) encBits) encBits) :
    ComputableTidilyInPolyTime (tma_K2 H) encBits encBits := by
  have hn := tma_idx_pt
  have ht : ComputableTidilyInPolyTime tma_N2 encBits encUnary :=
    tma_idx_pt.comp (tma_drop_pt (tma_succ_pt tma_idx_pt 1))
  have hs : ComputableTidilyInPolyTime (fun y : List Bool => y.idxOf false + tma_N2 y + 2)
      encBits encUnary := by fun_prop
  have h1 := ComputableTidilyInPolyTime.unframe.comp (tma_drop_pt hs)
  exact hH.tidy.comp ((hn.prod ht).prod h1)
theorem ptc_effective_transform (f : List Bool → List Bool)
    (hf : QAlgorithms.Complexity.PolyTimeComputable f)
    (H : (ℕ × ℕ) × List Bool → List Bool)
    (hH : ComputableInPolyTime H (encPair (encPair encUnary encUnary) encBits) encBits) :
    ∃ F : List Bool → List Bool, QAlgorithms.Complexity.PolyTimeComputable F ∧
      ∀ n t, F (codeNat n ++ codeNat t) = H ((n, t), f (codeNat n ++ codeNat t)) := by
  refine ⟨fun x => tma_K2 H (x ++ frame (f x)), ?_, ?_⟩
  · exact tma_ptc_comp (tma_frame_ptc hf)
      (tma_ptc_of_plain (ComputableInPolyTime.of_tidy (tma_K2_pt H hH)))
  · intro n t
    set E := f (codeNat n ++ codeNat t)
    have hy : codeNat n ++ codeNat t ++ frame E = codeNat n ++ (codeNat t ++ frame E) := by
      simp [List.append_assoc]
    have hd1 : List.drop (n + 1) (codeNat n ++ (codeNat t ++ frame E)) = codeNat t ++ frame E := by
      have h := List.drop_left (l₁ := codeNat n) (l₂ := codeNat t ++ frame E)
      rwa [show (codeNat n).length = n + 1 by simp [codeNat]] at h
    have hd2 : List.drop (n + t + 2) (codeNat n ++ (codeNat t ++ frame E)) = frame E := by
      have h := List.drop_left (l₁ := codeNat n ++ codeNat t) (l₂ := frame E)
      rw [show (codeNat n ++ codeNat t).length = n + t + 2 by simp [codeNat]; omega,
        List.append_assoc] at h
      exact h
    have hN : tma_N2 (codeNat n ++ (codeNat t ++ frame E)) = t := by
      simp only [tma_N2, tma_idx_codeNat, hd1]
    have h2 := tma_unframe_frame_append E []
    rw [List.append_nil] at h2
    show tma_K2 H (codeNat n ++ codeNat t ++ frame E) = H ((n, t), E)
    rw [hy]
    simp only [tma_K2, tma_idx_codeNat, hN, hd2, h2]
end QC
end InvariantMoneySecurity.Decomposition
set_option autoImplicit false
noncomputable section
namespace InvariantMoneySecurity.Decomposition
namespace QC
open Turing.MultiTapeTM
def tmbI (L : List ℕ) : ℕ := L.getD 0 0
def tmbO (L : List ℕ) : ℕ := L.getD 1 0
def tmbW (L : List ℕ) : ℕ := L.getD 2 0
def tmbIW (L : List ℕ) : List ℕ := (L.drop 3).take (tmbI L)
def tmbOW (L : List ℕ) : List ℕ := (L.drop (3 + tmbI L)).take (tmbO L)
def tmbK (L : List ℕ) : ℕ := L.getD (3 + tmbI L + tmbO L) 0
def tmbG (L : List ℕ) : List ℕ :=
  (L.drop (4 + tmbI L + tmbO L)).take (L.length - (5 + tmbI L + tmbO L))
theorem tmb_fields (s : CircuitShape) (hs : ShapeWF s) :
    tmbI (natSeq s ++ [0]) = s.1 ∧ tmbO (natSeq s ++ [0]) = s.2.1 ∧
    tmbW (natSeq s ++ [0]) = s.2.2.1 ∧ tmbIW (natSeq s ++ [0]) = s.2.2.2.1 ∧
    tmbOW (natSeq s ++ [0]) = s.2.2.2.2.1 ∧
    tmbK (natSeq s ++ [0]) = s.2.2.2.2.2.length ∧
    tmbG (natSeq s ++ [0]) = s.2.2.2.2.2.flatMap gateBlocks := by
  obtain ⟨i, o, w, iw, ow, gs⟩ := s
  obtain ⟨hi, ho, -⟩ := hs
  simp only at hi ho
  subst hi ho
  have hL : natSeq (iw.length, ow.length, w, iw, ow, gs) ++ [0] =
      iw.length :: ow.length :: w :: (iw ++ (ow ++ (gs.length :: (gs.flatMap gateBlocks ++ [0])))) := by
    simp [natSeq]
  have hI : tmbI (natSeq (iw.length, ow.length, w, iw, ow, gs) ++ [0]) = iw.length := by
    rw [hL]; rfl
  have hO : tmbO (natSeq (iw.length, ow.length, w, iw, ow, gs) ++ [0]) = ow.length := by
    rw [hL]; rfl
  refine ⟨hI, hO, by rw [hL]; rfl, ?_, ?_, ?_, ?_⟩
  · unfold tmbIW; rw [hI, hL]; simp
  · unfold tmbOW; rw [hI, hO, hL]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [show 3 + iw.length = iw.length + 3 by omega, ← List.drop_drop]
    simp
  · unfold tmbK; rw [hI, hO, hL]
    simp only [List.getD_eq_getElem?_getD]
    rw [show 3 + iw.length + ow.length = (iw.length + (ow.length + 0)) + 3 by omega]
    simp [List.getElem?_append_right]
  · unfold tmbG; rw [hI, hO, hL]
    simp only [List.length_cons, List.length_append, List.length_singleton]
    rw [show 4 + iw.length + ow.length = (iw.length + (ow.length + 1)) + 3 by omega]
    simp only [List.drop_succ_cons, List.drop_zero]
    rw [← List.drop_drop, List.drop_left, ← List.drop_drop, List.drop_left]
    simp only [List.drop_succ_cons, List.drop_zero]
    have key : ∀ m, m = (List.flatMap gateBlocks gs).length →
        List.take m (List.flatMap gateBlocks gs ++ [0]) = List.flatMap gateBlocks gs := by
      intro m hm; subst hm; exact List.take_left
    apply key
    simp
    omega
@[fun_prop] theorem tmb_constU {γ : Type} {encIn : γ ↪ List Bool} (k : ℕ) :
    ComputableTidilyInPolyTime (fun _ : γ => k) encIn encUnary := ComputableTidilyInPolyTime.const k
@[fun_prop] theorem tmb_getD {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ} {idx : γ → ℕ}
    (hl : ComputableTidilyInPolyTime list encIn (encList encUnary))
    (hi : ComputableTidilyInPolyTime idx encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => (list x).getD (idx x) 0) encIn encUnary :=
  (ComputableTidilyInPolyTime.listGetD (encA := encUnary) (encL := encList encUnary) 0).comp
    (hl.prod hi)
theorem tmbI_pt : ComputableTidilyInPolyTime tmbI (encList encUnary) encUnary := by
  unfold tmbI; fun_prop
theorem tmbO_pt : ComputableTidilyInPolyTime tmbO (encList encUnary) encUnary := by
  unfold tmbO; fun_prop
theorem tmbW_pt : ComputableTidilyInPolyTime tmbW (encList encUnary) encUnary := by
  unfold tmbW; fun_prop
section
variable {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ}
@[fun_prop] theorem tmbI_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbI (list x)) encIn encUnary := tmbI_pt.comp h
@[fun_prop] theorem tmbO_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbO (list x)) encIn encUnary := tmbO_pt.comp h
@[fun_prop] theorem tmbW_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbW (list x)) encIn encUnary := tmbW_pt.comp h
end
theorem tmbIW_pt : ComputableTidilyInPolyTime tmbIW (encList encUnary) (encList encUnary) := by
  unfold tmbIW; fun_prop
theorem tmbOW_pt : ComputableTidilyInPolyTime tmbOW (encList encUnary) (encList encUnary) := by
  unfold tmbOW; fun_prop
theorem tmbK_pt : ComputableTidilyInPolyTime tmbK (encList encUnary) encUnary := by
  unfold tmbK; fun_prop
theorem tmbG_pt : ComputableTidilyInPolyTime tmbG (encList encUnary) (encList encUnary) := by
  unfold tmbG; fun_prop
def tmbCB (W : ℕ) : List ℕ := (List.range W).flatMap (fun j => gateBlocks (2, [j, W + j]))
theorem tmbCB_eq (W : ℕ) : tmbCB W =
    (List.range W).flatMap (fun j => [2 + 1 + ((j + 1) + ((W + j + 1) + 0)), 2, j, W + j]) := by
  simp [tmbCB, gateBlocks]
theorem tmbCB_pt : ComputableTidilyInPolyTime tmbCB encUnary (encList encUnary) := by
  have : tmbCB = fun W =>
      (List.range W).flatMap (fun j => [2 + 1 + ((j + 1) + ((W + j + 1) + 0)), 2, j, W + j]) := by
    funext W; exact tmbCB_eq W
  rw [this]; fun_prop
section
variable {γ : Type} {encIn : γ ↪ List Bool} {list : γ → List ℕ}
@[fun_prop] theorem tmbIW_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbIW (list x)) encIn (encList encUnary) := tmbIW_pt.comp h
@[fun_prop] theorem tmbOW_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbOW (list x)) encIn (encList encUnary) := tmbOW_pt.comp h
@[fun_prop] theorem tmbK_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbK (list x)) encIn encUnary := tmbK_pt.comp h
@[fun_prop] theorem tmbG_pt' (h : ComputableTidilyInPolyTime list encIn (encList encUnary)) :
    ComputableTidilyInPolyTime (fun x => tmbG (list x)) encIn (encList encUnary) := tmbG_pt.comp h
@[fun_prop] theorem tmbCB_pt' {W : γ → ℕ} (h : ComputableTidilyInPolyTime W encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => tmbCB (W x)) encIn (encList encUnary) := tmbCB_pt.comp h
end
def tmbGdouble (q : Polynomial ℕ) (p : ℕ × List ℕ) : List ℕ :=
  [tmbI p.2, tmbO p.2 + tmbO p.2, q.eval p.1 + q.eval p.1] ++ tmbIW p.2 ++
    ((tmbOW p.2).map (fun x => q.eval p.1 + x) ++ tmbOW p.2) ++
    [q.eval p.1 + tmbK p.2 + q.eval p.1 + tmbK p.2] ++
    (tmbCB (q.eval p.1) ++ tmbG p.2 ++ tmbCB (q.eval p.1) ++ tmbG p.2)
def tmbGmeas (q : Polynomial ℕ) (p : ℕ × List ℕ) : List ℕ :=
  [tmbI p.2, tmbO p.2, q.eval p.1 + q.eval p.1] ++ tmbIW p.2 ++ tmbOW p.2 ++
    [q.eval p.1 + tmbK p.2] ++ (tmbCB (q.eval p.1) ++ tmbG p.2)
def tmbGmarg (p : ℕ × List ℕ) : List ℕ :=
  [tmbI p.2, tmbO p.2 / 2, tmbW p.2] ++ tmbIW p.2 ++ (tmbOW p.2).take (tmbO p.2 / 2) ++
    [tmbK p.2] ++ tmbG p.2
theorem tmbGdouble_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbGdouble q)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbGdouble; fun_prop
theorem tmbGmeas_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbGmeas q)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbGmeas; fun_prop
theorem tmbGmarg_pt : ComputableInPolyTime tmbGmarg
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbGmarg; fun_prop
def tmbGsh {w : ℕ} (g : LocalGate w) : ℕ × List ℕ := (g.arity, List.ofFn fun j => (g.wires j).val)
theorem tmb_shape_eq {i o : ℕ} (C : Circuit i o) : C.shape =
    (i, o, C.width, List.ofFn (fun j => (C.inputWire j).val),
      List.ofFn (fun j => (C.outputWire j).val), C.gates.map tmbGsh) := rfl
@[simp] theorem tmb_emb1_val {w : ℕ} (W' : ℕ) (hW : w ≤ W') (j : Fin w) :
    (emb1 W' hW j).val = j.val := by simp [emb1]
@[simp] theorem tmb_emb2_val {w : ℕ} (W' : ℕ) (hW : w ≤ W') (j : Fin w) :
    (emb2 W' hW j).val = W' + j.val := by simp [emb2, Nat.add_comm]
theorem tmb_gsh_lift {w : ℕ} (W' : ℕ) (hW : w ≤ W') (g : LocalGate w) :
    tmbGsh (liftGate (emb1 W' hW) g) = tmbGsh g := by
  unfold tmbGsh liftGate
  congr 1
theorem tmb_gsh_cnot (W' : ℕ) (j : Fin W') :
    tmbGsh (cnotGate W' j) = (2, [j.val, W' + j.val]) := by
  have h0 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 0 = c := fun _ _ _ => rfl
  have h1 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 1 = t := fun _ _ _ => rfl
  have h2 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h (Fin.succ 0) = t :=
    fun _ _ _ => rfl
  unfold tmbGsh cnotGate permGate
  simp only [List.ofFn_succ, List.ofFn_zero, h0, h1, h2]
  simp [Nat.add_comm]
theorem tmb_gsh_swap (W' : ℕ) (j : Fin W') :
    tmbGsh (swapGate W' j) = (2, [j.val, W' + j.val]) := by
  have h0 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 0 = c := fun _ _ _ => rfl
  have h1 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h 1 = t := fun _ _ _ => rfl
  have h2 : ∀ (c t : Fin (W' + W')) (h : c ≠ t), pairEmb c t h (Fin.succ 0) = t :=
    fun _ _ _ => rfl
  unfold tmbGsh swapGate permGate
  simp only [List.ofFn_succ, List.ofFn_zero, h0, h1, h2]
  simp [Nat.add_comm]
theorem tmb_cnotLayer_blocks (W' : ℕ) :
    ((cnotLayer W').map tmbGsh).flatMap gateBlocks = tmbCB W' := by
  unfold cnotLayer tmbCB
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_map,
    List.flatMap_map]
  congr 1
theorem tmb_swapLayer_blocks (W' : ℕ) :
    ((swapLayer W').map tmbGsh).flatMap gateBlocks = tmbCB W' := by
  unfold swapLayer tmbCB
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_map,
    List.flatMap_map]
  congr 1
theorem tmb_lift_blocks {w : ℕ} (W' : ℕ) (hW : w ≤ W') (gs : List (LocalGate w)) :
    (gs.map (liftGate (emb1 W' hW))).map tmbGsh = gs.map tmbGsh := by
  simp [List.map_map, Function.comp_def, tmb_gsh_lift]
theorem tmb_doubleOut_left {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (j : Fin o) :
    doubleOut C W' hW (Fin.castAdd o j) = emb2 W' hW (C.outputWire j) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j))
    (Fin.castAdd o j) = _
  simp
theorem tmb_doubleOut_right {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') (j : Fin o) :
    doubleOut C W' hW (Fin.natAdd o j) = emb1 W' hW (C.outputWire j) := by
  show Fin.append (fun j => emb2 W' hW (C.outputWire j)) (fun j => emb1 W' hW (C.outputWire j))
    (Fin.natAdd o j) = _
  rw [Fin.append_right]
theorem tmb_doubleOut_ofFn {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (List.ofFn fun j => ((doubleOut C W' hW) j).val) =
      (List.ofFn fun j => (C.outputWire j).val).map (fun x => W' + x) ++
        List.ofFn fun j => (C.outputWire j).val := by
  rw [List.ofFn_add, List.map_ofFn]
  congr 1
  · apply List.ofFn_inj.mpr; funext j
    have : (Fin.castLE (Nat.le_add_right o o) j : Fin (o + o)) = Fin.castAdd o j := rfl
    simp only [Function.comp_apply]
    rw [this, tmb_doubleOut_left, tmb_emb2_val]
  · apply List.ofFn_inj.mpr; funext j
    rw [tmb_doubleOut_right, tmb_emb1_val]
theorem tmb_double_shape {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (doubleCircuit C W' hW).shape =
      (i, o + o, W' + W', List.ofFn (fun j => (C.inputWire j).val),
        (List.ofFn fun j => (C.outputWire j).val).map (fun x => W' + x) ++
          List.ofFn fun j => (C.outputWire j).val,
        (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW)) ++ swapLayer W' ++
          C.gates.map (liftGate (emb1 W' hW))).map tmbGsh) := by
  rw [tmb_shape_eq]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
  · show (List.ofFn fun j => ((emb1 W' hW) (C.inputWire j)).val) = _
    simp
  · show (List.ofFn fun j => ((doubleOut C W' hW) j).val) = _
    exact tmb_doubleOut_ofFn C W' hW
theorem tmb_double_natSeq {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    natSeq (doubleCircuit C W' hW).shape =
      [i, o + o, W' + W'] ++ C.shape.2.2.2.1 ++
        (C.shape.2.2.2.2.1.map (fun x => W' + x) ++ C.shape.2.2.2.2.1) ++
        [W' + C.shape.2.2.2.2.2.length + W' + C.shape.2.2.2.2.2.length] ++
        (tmbCB W' ++ C.shape.2.2.2.2.2.flatMap gateBlocks ++ tmbCB W' ++
          C.shape.2.2.2.2.2.flatMap gateBlocks) := by
  rw [tmb_double_shape, tmb_shape_eq]
  simp only [natSeq, List.map_append, List.flatMap_append, List.length_append, List.length_map,
    tmb_lift_blocks, tmb_cnotLayer_blocks, tmb_swapLayer_blocks]
  simp [cnotLayer, swapLayer]
theorem tmb_meas_natSeq {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    natSeq (measCircuit C W' hW).shape =
      [i, o, W' + W'] ++ C.shape.2.2.2.1 ++ C.shape.2.2.2.2.1 ++
        [W' + C.shape.2.2.2.2.2.length] ++
        (tmbCB W' ++ C.shape.2.2.2.2.2.flatMap gateBlocks) := by
  have hsh : (measCircuit C W' hW).shape =
      (i, o, W' + W', List.ofFn (fun j => (C.inputWire j).val),
        List.ofFn (fun j => (C.outputWire j).val),
        (cnotLayer W' ++ C.gates.map (liftGate (emb1 W' hW))).map tmbGsh) := by
    rw [tmb_shape_eq]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))))
    · show (List.ofFn fun j => ((emb1 W' hW) (C.inputWire j)).val) = _
      simp
    · show (List.ofFn fun j => ((emb1 W' hW) (C.outputWire j)).val) = _
      simp
  rw [hsh, tmb_shape_eq]
  simp only [natSeq, List.map_append, List.flatMap_append, List.length_append, List.length_map,
    tmb_lift_blocks, tmb_cnotLayer_blocks]
  simp [cnotLayer]
theorem tmb_marg_natSeq {i o : ℕ} (C : Circuit i (o + o)) :
    natSeq (marginalCircuit C).shape =
      [i, o, C.width] ++ C.shape.2.2.2.1 ++ C.shape.2.2.2.2.1.take o ++
        [C.shape.2.2.2.2.2.length] ++ C.shape.2.2.2.2.2.flatMap gateBlocks := by
  have hsh : (marginalCircuit C).shape =
      (i, o, C.width, List.ofFn (fun j => (C.inputWire j).val),
        (List.ofFn (fun j => (C.outputWire j).val)).take o, C.gates.map tmbGsh) := by
    rw [tmb_shape_eq]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
    show (List.ofFn fun j => (C.outputWire (Fin.castAdd o j)).val) = _
    rw [List.ofFn_add, List.take_left']
    · rfl
    · simp
  rw [hsh, tmb_shape_eq]
  rfl
theorem tmb_Gdouble_eq (q : Polynomial ℕ) (n : ℕ) {i o : ℕ} (C : Circuit i o)
    (hW : C.width ≤ q.eval n) :
    tmbGdouble q (n, natSeq C.shape ++ [0]) = natSeq (doubleCircuit C (q.eval n) hW).shape := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := tmb_fields C.shape (shape_wf C)
  rw [tmb_double_natSeq]
  simp only [tmbGdouble, h1, h2, h4, h5, h6, h7]
  rfl
theorem tmb_Gmeas_eq (q : Polynomial ℕ) (n : ℕ) {i o : ℕ} (C : Circuit i o)
    (hW : C.width ≤ q.eval n) :
    tmbGmeas q (n, natSeq C.shape ++ [0]) = natSeq (measCircuit C (q.eval n) hW).shape := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7⟩ := tmb_fields C.shape (shape_wf C)
  rw [tmb_meas_natSeq]
  simp only [tmbGmeas, h1, h2, h4, h5, h6, h7]
  rfl
theorem tmb_Gmarg_eq (n : ℕ) {i o : ℕ} (C : Circuit i (o + o)) :
    tmbGmarg (n, natSeq C.shape ++ [0]) = natSeq (marginalCircuit C).shape := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := tmb_fields C.shape (shape_wf C)
  rw [tmb_marg_natSeq]
  simp only [tmbGmarg, h1, h2, h3, h4, h5, h6, h7]
  have : C.shape.2.1 = o + o := rfl
  have h2o : (o + o) / 2 = o := by omega
  rw [this, h2o]
  rfl
def tmbCnotE : List ℝ := (cnotGate 1 0).entries
def tmbSwapE : List ℝ := (swapGate 1 0).entries
theorem tmb_cnot_entries (W' : ℕ) (j : Fin W') : (cnotGate W' j).entries = tmbCnotE := rfl
theorem tmb_swap_entries (W' : ℕ) (j : Fin W') : (swapGate W' j).entries = tmbSwapE := rfl
theorem tmb_lift_entries {w W : ℕ} (e : Fin w ↪ Fin W) (g : LocalGate w) :
    (liftGate e g).entries = g.entries := rfl
theorem tmb_perm_entries01 {W' : ℕ} (π : Bits 2 → Bits 2) (hπ : Function.Involutive π)
    (c t : Fin W') (h : c ≠ t) : ∀ r ∈ (permGate π hπ c t h).entries, r = 0 ∨ r = 1 := by
  intro r hr
  simp only [LocalGate.entries, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hr
  obtain ⟨a, -, b, -, hr⟩ := hr
  simp only [permGate, permMat] at hr
  rcases hr with hr | hr <;> split_ifs at hr <;> simp_all
theorem tmb_cnotE01 : ∀ r ∈ tmbCnotE, r = 0 ∨ r = 1 := tmb_perm_entries01 _ _ _ _ _
theorem tmb_swapE01 : ∀ r ∈ tmbSwapE, r = 0 ∨ r = 1 := tmb_perm_entries01 _ _ _ _ _
def tmbApprox (t : ℕ) (r : ℝ) : ℤ := if r = 1 then 2 ^ t else 0
theorem tmb_forall2_approx (t : ℕ) (L : List ℝ) (hL : ∀ r ∈ L, r = 0 ∨ r = 1) :
    List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t)
      (L.map (tmbApprox t)) L := by
  rw [List.forall₂_map_left_iff]
  apply List.forall₂_same.mpr
  intro r hr
  have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ t := by positivity
  rcases hL r hr with h | h <;> subst h <;> simp [tmbApprox, hpos]
theorem tmb_forall2_rep (t W : ℕ) (L : List ℝ) (hL : ∀ r ∈ L, r = 0 ∨ r = 1) :
    List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t)
      (List.replicate W (L.map (tmbApprox t))).flatten (List.replicate W L).flatten := by
  induction W with
  | zero => simp
  | succ W ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    exact List.rel_append (tmb_forall2_approx t L hL) ih
theorem tmb_layer_entries (W' : ℕ) :
    (cnotLayer W').flatMap LocalGate.entries = (List.replicate W' tmbCnotE).flatten ∧
    (swapLayer W').flatMap LocalGate.entries = (List.replicate W' tmbSwapE).flatten := by
  constructor
  · unfold cnotLayer
    rw [List.flatMap_def, List.map_ofFn]
    simp [Function.comp_def, tmb_cnot_entries, List.ofFn_const]
  · unfold swapLayer
    rw [List.flatMap_def, List.map_ofFn]
    simp [Function.comp_def, tmb_swap_entries, List.ofFn_const]
theorem tmb_lifted_entries {w W : ℕ} (e : Fin w ↪ Fin W) (gs : List (LocalGate w)) :
    (gs.map (liftGate e)).flatMap LocalGate.entries = gs.flatMap LocalGate.entries := by
  rw [List.flatMap_map]; rfl
theorem tmb_double_entries {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (doubleCircuit C W' hW).entries = (List.replicate W' tmbCnotE).flatten ++ C.entries ++
      (List.replicate W' tmbSwapE).flatten ++ C.entries := by
  simp only [Circuit.entries, doubleCircuit, List.flatMap_append, tmb_lifted_entries,
    (tmb_layer_entries W').1, (tmb_layer_entries W').2]
theorem tmb_meas_entries {i o : ℕ} (C : Circuit i o) (W' : ℕ) (hW : C.width ≤ W') :
    (measCircuit C W' hW).entries = (List.replicate W' tmbCnotE).flatten ++ C.entries := by
  simp only [Circuit.entries, measCircuit, List.flatMap_append, tmb_lifted_entries,
    (tmb_layer_entries W').1]
theorem tmb_digits_two_pow (t : ℕ) : Nat.digits 2 (2 ^ t) = List.replicate t 0 ++ [1] := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.digits_def' (by norm_num) (by positivity)]
    rw [show 2 ^ (t + 1) % 2 = 0 by simp [Nat.pow_succ], show 2 ^ (t + 1) / 2 = 2 ^ t by
      simp [Nat.pow_succ], ih]
    simp [List.replicate_succ]
theorem tmb_codeInt_pow (t : ℕ) : codeInt ((2 : ℤ) ^ t) =
    [false] ++ (List.replicate (t + 1) true ++ [false] ++ (List.replicate t false ++ [true])) := by
  have h1 : ((2 : ℤ) ^ t).natAbs = 2 ^ t := by simp [Int.natAbs_pow]
  have h2 : ¬ ((2 : ℤ) ^ t < 0) := by push Not; positivity
  simp only [codeInt, codeBits, h1, tmb_digits_two_pow, h2, decide_false]
  simp [List.map_replicate]
theorem tmb_codeInt_zero : codeInt (0 : ℤ) = [false, false] := by
  simp [codeInt, codeBits]
def tmbCodes (L : List ℝ) (t : ℕ) : List Bool := (L.map fun r => codeInt (tmbApprox t r)).flatten
theorem tmbCodes_pt (L : List ℝ) : ComputableTidilyInPolyTime (tmbCodes L) encUnary encBits := by
  unfold tmbCodes
  apply ComputableTidilyInPolyTime.bitsFlatten
  apply ComputableTidilyInPolyTime.mapConst
  intro r _
  by_cases hr : r = 1
  · have : (fun t => codeInt (tmbApprox t r)) = fun t =>
        [false] ++ (List.replicate (t + 1) true ++ [false] ++ (List.replicate t false ++ [true])) := by
      funext t; simp [tmbApprox, hr, tmb_codeInt_pow]
    rw [this]; fun_prop
  · have : (fun t => codeInt (tmbApprox t r)) = fun _ => [false, false] := by
      funext t; simp [tmbApprox, hr, tmb_codeInt_zero]
    rw [this]; exact ComputableTidilyInPolyTime.const _
@[fun_prop] theorem tmbCodes_pt' {γ : Type} {encIn : γ ↪ List Bool} (L : List ℝ) {t : γ → ℕ}
    (h : ComputableTidilyInPolyTime t encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => tmbCodes L (t x)) encIn encBits := (tmbCodes_pt L).comp h
def tmbHdouble (q : Polynomial ℕ) (p : (ℕ × ℕ) × List Bool) : List Bool :=
  (List.replicate (q.eval p.1.1) (tmbCodes tmbCnotE p.1.2)).flatten ++ p.2 ++
    (List.replicate (q.eval p.1.1) (tmbCodes tmbSwapE p.1.2)).flatten ++ p.2
def tmbHmeas (q : Polynomial ℕ) (p : (ℕ × ℕ) × List Bool) : List Bool :=
  (List.replicate (q.eval p.1.1) (tmbCodes tmbCnotE p.1.2)).flatten ++ p.2
theorem tmbHdouble_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbHdouble q)
    (encPair (encPair encUnary encUnary) encBits) encBits := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbHdouble; fun_prop
theorem tmbHmeas_pt (q : Polynomial ℕ) : ComputableInPolyTime (tmbHmeas q)
    (encPair (encPair encUnary encUnary) encBits) encBits := by
  apply ComputableInPolyTime.of_tidy
  unfold tmbHmeas; fun_prop
theorem tmb_codes_rep (L : List ℝ) (t W : ℕ) :
    (((List.replicate W (L.map (tmbApprox t))).flatten).map codeInt).flatten =
      (List.replicate W (tmbCodes L t)).flatten := by
  induction W with
  | zero => simp
  | succ W ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.flatten_append, ih,
      tmbCodes, List.map_map]
    rfl
theorem tmb_forall2_toReal (t : ℕ) {Z : List ℤ} {E : List ℝ}
    (h : List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E) :
    List.Forall₂ (fun a r => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab ih
theorem tmb_forall2_ofReal (t : ℕ) {Z : List ℤ} {E : List ℝ}
    (h : List.Forall₂ (fun a r => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E) :
    List.Forall₂ (fun (a : ℤ) (r : ℝ) => |(a : ℝ) / (2 : ℝ) ^ t - r| ≤ (2 : ℝ)⁻¹ ^ t) Z E := by
  induction Z generalizing E with
  | nil => cases h; exact List.Forall₂.nil
  | cons a Z ih =>
    cases h with
    | cons hab hrest => exact List.Forall₂.cons hab (ih hrest)
theorem tmb_blocks_ser (sh : CircuitShape) : blocks (ser sh ++ [false]) = natSeq sh ++ [0] := by
  rw [ser, blocks_flatMap_codeNat]; rfl
theorem qpt_double_circuit {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ (W' : ℕ → ℕ) (hW : ∀ n, (B.circuit n).width ≤ W' n) (A : QPT i (fun n => o n + o n)),
      ∀ n, A.circuit n = doubleCircuit (B.circuit n) (W' n) (hW n) := by
  obtain ⟨q, hq⟩ := B.bound
  have hW : ∀ n, (B.circuit n).width ≤ q.eval n := fun n => (hq n).1
  refine ⟨fun n => q.eval n, hW,
    { circuit := fun n => doubleCircuit (B.circuit n) (q.eval n) (hW n)
      bound := ?_, uniform := ?_, effective := ?_ }, fun n => rfl⟩
  · refine ⟨q + q + q + q, fun n => ⟨?_, ?_⟩⟩
    · simp only [doubleCircuit, Polynomial.eval_add]; omega
    · have := (hq n).2
      simp only [doubleCircuit, cnotLayer, swapLayer, List.length_append, List.length_map,
        List.length_ofFn, Polynomial.eval_add]
      omega
  · obtain ⟨fB, hfB, hrB⟩ := B.uniform
    obtain ⟨F, hF, hFeq⟩ := ptc_uniform_transform fB hfB (tmbGdouble q) (tmbGdouble_pt q)
    refine ⟨F, hF, fun n => ?_⟩
    show readCircuit (F (codeNat n)) = some (doubleCircuit (B.circuit n) (q.eval n) (hW n)).shape
    rw [hFeq n, (readCircuit_eq_some (hrB n)).1, tmb_blocks_ser,
      tmb_Gdouble_eq q n (B.circuit n) (hW n)]
    exact readCircuit_ser _ (shape_wf _)
  · obtain ⟨zB, fB, hfB, hfeq, hfz⟩ := B.effective
    obtain ⟨F, hF, hFeq⟩ := ptc_effective_transform fB hfB (tmbHdouble q) (tmbHdouble_pt q)
    refine ⟨fun n t => (List.replicate (q.eval n) (tmbCnotE.map (tmbApprox t))).flatten ++ zB n t ++
      (List.replicate (q.eval n) (tmbSwapE.map (tmbApprox t))).flatten ++ zB n t, F, hF, ?_, ?_⟩
    · intro n t
      rw [hFeq, hfeq]
      simp only [tmbHdouble, List.map_append, List.flatten_append, tmb_codes_rep]
    · intro n t
      show List.Forall₂ _ _ (doubleCircuit (B.circuit n) (q.eval n) (hW n)).entries
      have hz := tmb_forall2_ofReal t (hfz n t)
      apply tmb_forall2_toReal
      rw [tmb_double_entries]
      exact List.rel_append (List.rel_append (List.rel_append
        (tmb_forall2_rep t _ _ tmb_cnotE01) hz) (tmb_forall2_rep t _ _ tmb_swapE01))
        hz
theorem qpt_meas_circuit {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ (W' : ℕ → ℕ) (hW : ∀ n, (B.circuit n).width ≤ W' n) (A : QPT i o),
      ∀ n, A.circuit n = measCircuit (B.circuit n) (W' n) (hW n) := by
  obtain ⟨q, hq⟩ := B.bound
  have hW : ∀ n, (B.circuit n).width ≤ q.eval n := fun n => (hq n).1
  refine ⟨fun n => q.eval n, hW,
    { circuit := fun n => measCircuit (B.circuit n) (q.eval n) (hW n)
      bound := ?_, uniform := ?_, effective := ?_ }, fun n => rfl⟩
  · refine ⟨q + q, fun n => ⟨?_, ?_⟩⟩
    · simp only [measCircuit, Polynomial.eval_add]; omega
    · have := (hq n).2
      simp only [measCircuit, cnotLayer, List.length_append, List.length_map,
        List.length_ofFn, Polynomial.eval_add]
      omega
  · obtain ⟨fB, hfB, hrB⟩ := B.uniform
    obtain ⟨F, hF, hFeq⟩ := ptc_uniform_transform fB hfB (tmbGmeas q) (tmbGmeas_pt q)
    refine ⟨F, hF, fun n => ?_⟩
    show readCircuit (F (codeNat n)) = some (measCircuit (B.circuit n) (q.eval n) (hW n)).shape
    rw [hFeq n, (readCircuit_eq_some (hrB n)).1, tmb_blocks_ser,
      tmb_Gmeas_eq q n (B.circuit n) (hW n)]
    exact readCircuit_ser _ (shape_wf _)
  · obtain ⟨zB, fB, hfB, hfeq, hfz⟩ := B.effective
    obtain ⟨F, hF, hFeq⟩ := ptc_effective_transform fB hfB (tmbHmeas q) (tmbHmeas_pt q)
    refine ⟨fun n t => (List.replicate (q.eval n) (tmbCnotE.map (tmbApprox t))).flatten ++ zB n t,
      F, hF, ?_, ?_⟩
    · intro n t
      rw [hFeq, hfeq]
      simp only [tmbHmeas, List.map_append, List.flatten_append, tmb_codes_rep]
    · intro n t
      show List.Forall₂ _ _ (measCircuit (B.circuit n) (q.eval n) (hW n)).entries
      have hz := tmb_forall2_ofReal t (hfz n t)
      apply tmb_forall2_toReal
      rw [tmb_meas_entries]
      exact List.rel_append (tmb_forall2_rep t _ _ tmb_cnotE01) hz
theorem qpt_marginal_circuit {i o : ℕ → ℕ} (B : QPT i (fun n => o n + o n)) :
    ∃ A : QPT i o, ∀ n, A.circuit n = marginalCircuit (B.circuit n) := by
  refine ⟨{ circuit := fun n => marginalCircuit (B.circuit n)
            bound := ?_, uniform := ?_, effective := ?_ }, fun n => rfl⟩
  · obtain ⟨q, hq⟩ := B.bound
    exact ⟨q, fun n => hq n⟩
  · obtain ⟨fB, hfB, hrB⟩ := B.uniform
    obtain ⟨F, hF, hFeq⟩ := ptc_uniform_transform fB hfB tmbGmarg tmbGmarg_pt
    refine ⟨F, hF, fun n => ?_⟩
    show readCircuit (F (codeNat n)) = some (marginalCircuit (B.circuit n)).shape
    rw [hFeq n, (readCircuit_eq_some (hrB n)).1, tmb_blocks_ser, tmb_Gmarg_eq n (B.circuit n)]
    exact readCircuit_ser _ (shape_wf _)
  · obtain ⟨zB, fB, hfB, hfeq, hfz⟩ := B.effective
    exact ⟨zB, fB, hfB, hfeq, fun n t => hfz n t⟩
end QC
end InvariantMoneySecurity.Decomposition
set_option autoImplicit false
noncomputable section
namespace InvariantMoneySecurity.Decomposition.Infra
open InvariantMoneySecurity.Decomposition
theorem qpt_double {i o : ℕ → ℕ} (B : QPT i o) :
    ∃ A : QPT i (fun n => o n + o n), ∀ n (a : Bits (i n)),
      A.run n (ketbra (basisVector a)) =
        kronSplit (B.run n (ketbra (basisVector a))) (B.run n (ketbra (basisVector a))) := by
  obtain ⟨W', hW, A, hA⟩ := QC.qpt_double_circuit B
  refine ⟨A, fun n a => ?_⟩
  show (A.circuit n).run _ = _
  rw [hA n]
  exact QC.run_doubleCircuit _ _ _ _
theorem qpt_measure {i o : ℕ → ℕ} (A : QPT i o) :
    ∃ A' : QPT i o, ∀ n (ρ : Matrix (Bits (i n)) (Bits (i n)) ℂ),
      A'.run n ρ = A.run n (dephase ρ) := by
  obtain ⟨W', hW, A', hA'⟩ := QC.qpt_meas_circuit A
  refine ⟨A', fun n ρ => ?_⟩
  show (A'.circuit n).run _ = _
  rw [hA' n]
  exact QC.run_measCircuit _ _ _ _
theorem qpt_marginal {i o : ℕ → ℕ} (A : QPT i (fun n => o n + o n)) :
    ∃ B : QPT i o, ∀ n (ρ : Matrix (Bits (i n)) (Bits (i n)) ℂ),
      B.run n ρ = firstMarginal (A.run n ρ) := by
  obtain ⟨B, hB⟩ := QC.qpt_marginal_circuit A
  refine ⟨B, fun n ρ => ?_⟩
  show (B.circuit n).run _ = _
  rw [hB n]
  exact QC.run_marginalCircuit _ _
end InvariantMoneySecurity.Decomposition.Infra
set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
namespace InvariantMoneySecurity.Decomposition.LA1
open InvariantMoneySecurity.Decomposition
open Classical
def splitEquiv {m w : ℕ} (emb : Fin m ↪ Fin w) :
    Bits w ≃ Bits m × ({j : Fin w // j ∉ Set.range emb} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun j => j ∈ Set.range emb) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective emb emb.injective).symm (Equiv.refl Bool))
      (Equiv.refl _))
theorem split_fst {m w : ℕ} (emb : Fin m ↪ Fin w) (a : Bits w) :
    (splitEquiv emb a).1 = a ∘ emb := by
  funext k; rfl
theorem split_snd {m w : ℕ} (emb : Fin m ↪ Fin w) (a : Bits w)
    (j : {j : Fin w // j ∉ Set.range emb}) : (splitEquiv emb a).2 j = a j.val := rfl
theorem agree_iff {m w : ℕ} (emb : Fin m ↪ Fin w) (a b : Bits w) :
    (∀ j, j ∉ Set.range emb → a j = b j) ↔ (splitEquiv emb a).2 = (splitEquiv emb b).2 := by
  constructor
  · intro h; funext j; rw [split_snd, split_snd]; exact h j j.2
  · intro h j hj
    have := congrFun h ⟨j, hj⟩
    simpa [split_snd] using this
theorem gate_op_eq {w : ℕ} (g : LocalGate w) :
    g.operator = (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) g.matrix
      (1 : Matrix ({j : Fin w // j ∉ Set.range g.wires} → Bool)
        ({j : Fin w // j ∉ Set.range g.wires} → Bool) ℂ)).submatrix
      (splitEquiv g.wires) (splitEquiv g.wires) := by
  ext a b
  simp only [LocalGate.operator, Matrix.submatrix_apply]
  rw [show splitEquiv g.wires a = ((splitEquiv g.wires a).1, (splitEquiv g.wires a).2) from rfl,
    show splitEquiv g.wires b = ((splitEquiv g.wires b).1, (splitEquiv g.wires b).2) from rfl,
    Matrix.kronecker_apply, split_fst, split_fst]
  by_cases h : ∀ j, j ∉ Set.range g.wires → a j = b j
  · rw [if_pos h, (agree_iff g.wires a b).1 h, Matrix.one_apply_eq, mul_one]
  · rw [if_neg h, Matrix.one_apply_ne (fun e => h ((agree_iff g.wires a b).2 e)), mul_zero]
theorem gate_unitary {w : ℕ} (g : LocalGate w) :
    g.operator.conjTranspose * g.operator = 1 := by
  rw [gate_op_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, g.unitary,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
theorem foldl_unitary {w : ℕ} (gs : List (LocalGate w)) (U : Matrix (Bits w) (Bits w) ℂ)
    (hU : U.conjTranspose * U = 1) :
    (gs.foldl (fun U g => g.operator * U) U).conjTranspose *
      (gs.foldl (fun U g => g.operator * U) U) = 1 := by
  induction gs generalizing U with
  | nil => simpa using hU
  | cons g gs ih =>
    rw [List.foldl_cons]
    apply ih
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.operator.conjTranspose,
      gate_unitary, Matrix.one_mul, hU]
theorem circ_unitary {i o : ℕ} (C : Circuit i o) : C.operator.conjTranspose * C.operator = 1 := by
  unfold Circuit.operator
  exact foldl_unitary _ _ (by simp)
theorem init_apply {i o : ℕ} (C : Circuit i o) (a : Bits C.width) (b : Bits i) :
    C.initializer a b = if splitEquiv C.inputWire a = (b, fun _ => false) then 1 else 0 := by
  unfold Circuit.initializer
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext ?_ ?_
    · rw [split_fst]; exact h1
    · funext j; rw [split_snd]; exact h2 j j.2
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← split_fst]; exact congrArg Prod.fst h
    · intro j hj
      have := congrFun (congrArg Prod.snd h) ⟨j, hj⟩
      rwa [split_snd] at this
theorem init_isometry {i o : ℕ} (C : Circuit i o) :
    C.initializer.conjTranspose * C.initializer = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, init_apply]
  rw [Finset.sum_eq_single ((splitEquiv C.inputWire).symm (b, fun _ => false))]
  · simp only [Equiv.apply_symm_apply, if_true, star_one, one_mul]
    by_cases h : b = b'
    · subst h; simp
    · rw [if_neg, Matrix.one_apply_ne h]
      intro e; exact h (congrArg Prod.fst e)
  · intro a _ ha
    have : splitEquiv C.inputWire a ≠ (b, fun _ => false) := by
      intro e; apply ha; rw [← e]; simp
    simp [this]
  · simp
def sigma {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    Matrix (Bits C.width) (Bits C.width) ℂ :=
  C.operator * (C.initializer * ρ * C.initializer.conjTranspose) * C.operator.conjTranspose
theorem sigma_psd {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ)
    (hρ : ρ.PosSemidef) : (sigma C ρ).PosSemidef :=
  (hρ.mul_mul_conjTranspose_same _).mul_mul_conjTranspose_same _
theorem sigma_trace {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    (sigma C ρ).trace = ρ.trace := by
  unfold sigma
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, circ_unitary, Matrix.one_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, init_isometry, Matrix.one_mul]
theorem run_eq {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ) :
    C.run ρ = ∑ q, (sigma C ρ).submatrix
      (fun x => (splitEquiv C.outputWire).symm (x, q))
      (fun x => (splitEquiv C.outputWire).symm (x, q)) := by
  ext x y
  set e := splitEquiv C.outputWire
  have key : ∀ a b : Bits C.width,
      (a ∘ C.outputWire = x ∧ b ∘ C.outputWire = y ∧
        ∀ j, j ∉ Set.range C.outputWire → a j = b j) ↔
      ((e a).1 = x ∧ (e b).1 = y ∧ (e a).2 = (e b).2) := by
    intro a b; rw [split_fst, split_fst, agree_iff]
  simp only [Circuit.run, Matrix.sum_apply, Matrix.submatrix_apply]
  trans ∑ a, ∑ b, if ((e a).1 = x ∧ (e b).1 = y ∧ (e a).2 = (e b).2) then sigma C ρ a b else 0
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => if_congr (key a b) rfl rfl
  rw [← e.symm.sum_comp]
  simp_rw [← e.symm.sum_comp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single (y, q)]
    · simp
    · intro v _ hv
      rw [if_neg]; rintro ⟨-, h1, h2⟩; exact hv (Prod.ext h1 h2.symm)
    · simp
  · intro p _ hp
    apply Finset.sum_eq_zero; intro q _
    apply Finset.sum_eq_zero; intro v _
    rw [if_neg]; rintro ⟨h, -⟩; exact hp h
  · simp
end InvariantMoneySecurity.Decomposition.LA1
open InvariantMoneySecurity.Decomposition in
theorem InvariantMoneySecurity.Decomposition.Infra.circuit_run_density {i o : ℕ} (C : Circuit i o) (ρ : Matrix (Bits i) (Bits i) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    (C.run ρ).PosSemidef ∧ (C.run ρ).trace = 1 := by
  rw [InvariantMoneySecurity.Decomposition.LA1.run_eq]
  constructor
  · exact Matrix.posSemidef_sum _ fun q _ =>
      (InvariantMoneySecurity.Decomposition.LA1.sigma_psd C ρ hρ).submatrix _
  · rw [Matrix.trace_sum, ← htr, ← InvariantMoneySecurity.Decomposition.LA1.sigma_trace C ρ]
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (InvariantMoneySecurity.Decomposition.LA1.splitEquiv C.outputWire).symm.sum_comp
      (fun a => InvariantMoneySecurity.Decomposition.LA1.sigma C ρ a a)
set_option autoImplicit false
open scoped ComplexOrder MatrixOrder Kronecker
namespace InvariantMoneySecurity.Decomposition.LA2
open InvariantMoneySecurity.Decomposition Matrix
variable {n : ℕ} (D : FiniteScheme n)
theorem LA2_move_conjT (j : Fin D.moveCount) :
    (D.moveOperator j)ᴴ = D.moveOperator (D.inverseIndex j) := by
  ext y x
  simp only [conjTranspose_apply, FiniteScheme.moveOperator, D.inverse_eq]
  by_cases hy : y ∈ D.ground <;> by_cases hx : x ∈ D.ground
  · simp only [hy, hx, dite_true]
    have : (D.move j ⟨y, hy⟩).val = x ↔ ((D.move j).symm ⟨x, hx⟩).val = y := by
      constructor
      · intro h; rw [← Subtype.ext_iff.mpr (show (D.move j ⟨y, hy⟩).val = (⟨x, hx⟩ : D.Object).val from h)]
        simp
      · intro h
        have h2 : (D.move j).symm ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext h
        rw [← h2]; simp
    by_cases h : (D.move j ⟨y, hy⟩).val = x
    · simp [h, this.mp h]
    · have h' : ¬ ((D.move j).symm ⟨x, hx⟩).val = y := fun e => h (this.mpr e)
      simp [h, h']
  · simp only [hy, hx, dite_true, dite_false]
    have : ¬ (D.move j ⟨y, hy⟩).val = x := fun e => hx (e ▸ (D.move j ⟨y, hy⟩).2)
    simp [this]
  · simp only [hy, hx, dite_true, dite_false]
    have : ¬ ((D.move j).symm ⟨x, hx⟩).val = y := fun e => hy (e ▸ ((D.move j).symm ⟨x, hx⟩).2)
    simp [this]
  · simp [hy, hx]
theorem LA2_ground_herm : (D.groundProjector)ᴴ = D.groundProjector := by
  unfold FiniteScheme.groundProjector
  rw [diagonal_conjTranspose]; congr 1; funext x; split_ifs <;> simp_all
theorem LA2_serial_herm (p : Bits D.serialBits) : (D.serialProjector p)ᴴ = D.serialProjector p := by
  unfold FiniteScheme.serialProjector
  rw [diagonal_conjTranspose]; congr 1; funext x; split_ifs <;> simp_all
theorem LA2_walk_herm : (D.walk)ᴴ = D.walk := by
  unfold FiniteScheme.walk
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_smul, conjTranspose_sum, LA2_ground_herm]
  simp_rw [LA2_move_conjT]
  rw [Equiv.sum_comp D.inverseIndex (fun j => D.moveOperator j)]
  simp
noncomputable def LA2_N {α : Type} [Fintype α] (v : α → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖
theorem LA2_N_sq {α : Type} [Fintype α] (v : α → ℂ) : LA2_N v ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  unfold LA2_N; rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
theorem LA2_N_nonneg {α : Type} [Fintype α] (v : α → ℂ) : 0 ≤ LA2_N v := norm_nonneg _
theorem LA2_N_add {α : Type} [Fintype α] (v w : α → ℂ) : LA2_N (v + w) ≤ LA2_N v + LA2_N w := by
  unfold LA2_N; rw [WithLp.toLp_add]; exact norm_add_le _ _
theorem LA2_N_smul {α : Type} [Fintype α] (c : ℂ) (v : α → ℂ) : LA2_N (c • v) = ‖c‖ * LA2_N v := by
  unfold LA2_N; rw [WithLp.toLp_smul]; exact norm_smul _ _
theorem LA2_N_sum {α ι : Type} [Fintype α] (s : Finset ι) (v : ι → α → ℂ) :
    LA2_N (∑ j ∈ s, v j) ≤ ∑ j ∈ s, LA2_N (v j) := by
  unfold LA2_N; rw [WithLp.toLp_sum]; exact norm_sum_le _ _
theorem LA2_N_le_of_sq {α β : Type} [Fintype α] [Fintype β] (v : α → ℂ) (w : β → ℂ)
    (h : ∑ x, ‖v x‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2) : LA2_N v ≤ LA2_N w := by
  rw [← LA2_N_sq, ← LA2_N_sq] at h
  exact (pow_le_pow_iff_left₀ (LA2_N_nonneg v) (LA2_N_nonneg w) two_ne_zero).mp h
theorem LA2_diag01 {α : Type} [Fintype α] [DecidableEq α] (P : α → Prop) [DecidablePred P]
    (v : α → ℂ) : LA2_N (diagonal (fun x => if P x then (1 : ℂ) else 0) *ᵥ v) ≤ LA2_N v := by
  apply LA2_N_le_of_sq
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mulVec_diagonal]
  split_ifs <;> simp
theorem LA2_ground_contr (v : Bits n → ℂ) : LA2_N (D.groundProjector *ᵥ v) ≤ LA2_N v := by
  unfold FiniteScheme.groundProjector; exact LA2_diag01 _ v
theorem LA2_serial_contr (p : Bits D.serialBits) (v : Bits n → ℂ) :
    LA2_N (D.serialProjector p *ᵥ v) ≤ LA2_N v := by
  unfold FiniteScheme.serialProjector; exact LA2_diag01 _ v
theorem LA2_move_mulVec (j : Fin D.moveCount) (v : Bits n → ℂ) (y : Bits n) :
    (D.moveOperator j *ᵥ v) y =
      if hy : y ∈ D.ground then v ((D.move j).symm ⟨y, hy⟩).val else 0 := by
  rw [mulVec, dotProduct]
  split_ifs with hy
  · rw [Finset.sum_eq_single ((D.move j).symm ⟨y, hy⟩).val]
    · simp [FiniteScheme.moveOperator]
    · intro x _ hx
      simp only [FiniteScheme.moveOperator]
      split_ifs with h1 h2
      · exfalso; apply hx
        have : D.move j ⟨x, h1⟩ = ⟨y, hy⟩ := Subtype.ext h2
        rw [← this]; simp
      · simp
      · simp
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    simp only [FiniteScheme.moveOperator]
    split_ifs with h1 h2
    · exact absurd (h2 ▸ (D.move j ⟨x, h1⟩).2) hy
    · simp
    · simp
theorem LA2_sum_obj (F : Bits n → ℝ) (hF : ∀ y, y ∉ D.ground → F y = 0) :
    ∑ y, F y = ∑ y : D.Object, F y.val := by
  have h1 : ∑ y ∈ D.ground, F y = ∑ y, F y :=
    Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => hF y hy)
  rw [← h1]
  exact (Finset.sum_coe_sort D.ground F).symm
theorem LA2_sum_obj_le (F : Bits n → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ y : D.Object, F y.val ≤ ∑ y, F y := by
  calc ∑ y : D.Object, F y.val = ∑ y ∈ D.ground, F y := Finset.sum_coe_sort D.ground F
    _ ≤ ∑ y, F y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun y _ _ => hF y)
theorem LA2_move_contr (j : Fin D.moveCount) (v : Bits n → ℂ) :
    LA2_N (D.moveOperator j *ᵥ v) ≤ LA2_N v := by
  apply LA2_N_le_of_sq
  simp_rw [LA2_move_mulVec]
  rw [LA2_sum_obj D _ (fun y hy => by simp [hy])]
  simp only [Subtype.coe_eta, dif_pos (Subtype.prop _)]
  rw [Equiv.sum_comp (D.move j).symm (fun y : D.Object => ‖v y.val‖ ^ 2)]
  exact LA2_sum_obj_le D (fun y => ‖v y‖ ^ 2) (fun y => by positivity)
theorem LA2_walk_contr (v : Bits n → ℂ) : LA2_N (D.walk *ᵥ v) ≤ LA2_N v := by
  unfold FiniteScheme.walk
  rw [smul_mulVec, add_mulVec, smul_mulVec, sum_mulVec]
  have hm : (0 : ℝ) < D.moveCount := by exact_mod_cast D.moves_nonempty
  calc LA2_N ((1 / 2 : ℂ) • (D.groundProjector *ᵥ v +
        (D.moveCount : ℂ)⁻¹ • ∑ j, D.moveOperator j *ᵥ v))
      = (1/2) * LA2_N (D.groundProjector *ᵥ v +
        (D.moveCount : ℂ)⁻¹ • ∑ j, D.moveOperator j *ᵥ v) := by
        rw [LA2_N_smul]; norm_num
    _ ≤ (1/2) * (LA2_N v + (D.moveCount : ℝ)⁻¹ * ∑ j : Fin D.moveCount, LA2_N v) := by
        gcongr
        refine (LA2_N_add _ _).trans (add_le_add (LA2_ground_contr D v) ?_)
        rw [LA2_N_smul]
        have : ‖((D.moveCount : ℂ)⁻¹)‖ = (D.moveCount : ℝ)⁻¹ := by
          rw [norm_inv]; simp
        rw [this]
        gcongr
        exact (LA2_N_sum _ _).trans (Finset.sum_le_sum fun j _ => LA2_move_contr D j v)
    _ = LA2_N v := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
theorem LA2_walk_pow_contr (r : ℕ) (v : Bits n → ℂ) : LA2_N ((D.walk ^ r) *ᵥ v) ≤ LA2_N v := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← mulVec_mulVec]
    exact (ih _).trans (LA2_walk_contr D v)
theorem LA2_effect_eq (p : Bits D.serialBits) (r : ℕ) :
    D.verifyEffect p r = (D.walk ^ r * D.serialProjector p)ᴴ * (D.walk ^ r * D.serialProjector p) := by
  unfold FiniteScheme.verifyEffect
  rw [conjTranspose_mul, conjTranspose_pow, LA2_walk_herm, LA2_serial_herm, two_mul, pow_add]
  simp only [Matrix.mul_assoc]
theorem LA2_effect_psd (p : Bits D.serialBits) (r : ℕ) : (D.verifyEffect p r).PosSemidef := by
  rw [LA2_effect_eq]; exact posSemidef_conjTranspose_mul_self _
theorem LA2_dot_self {α : Type} [Fintype α] (v : α → ℂ) :
    star v ⬝ᵥ v = ((LA2_N v ^ 2 : ℝ) : ℂ) := by
  rw [LA2_N_sq, dotProduct]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [Complex.conj_mul']
theorem LA2_one_sub_effect_psd (p : Bits D.serialBits) (r : ℕ) :
    (1 - D.verifyEffect p r).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · exact (isHermitian_one).sub (LA2_effect_psd D p r).1
  · set K := D.walk ^ r * D.serialProjector p
    rw [LA2_effect_eq, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_mulVec, ← star_mulVec, LA2_dot_self, LA2_dot_self, ← Complex.ofReal_sub,
      Complex.zero_le_real, sub_nonneg]
    have h1 : LA2_N (K *ᵥ x) ≤ LA2_N x := by
      simp only [K, ← mulVec_mulVec]
      exact (LA2_walk_pow_contr D r _).trans (LA2_serial_contr D p x)
    gcongr
    exact LA2_N_nonneg _
theorem LA2_trace_mul_nonneg {α : Type} [Fintype α] [DecidableEq α] {A B : Matrix α α ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.mul_mul_conjTranspose_same X).trace_nonneg
theorem LA2_left_append {a b : ℕ} (x : Bits a) (y : Bits b) : leftBits (appendBits x y) = x := by
  funext j; simp [leftBits, appendBits]
theorem LA2_right_append {a b : ℕ} (x : Bits a) (y : Bits b) : rightBits (appendBits x y) = y := by
  funext j; simp [rightBits, appendBits]
theorem LA2_append_split {a b : ℕ} (X : Bits (a + b)) : appendBits (leftBits X) (rightBits X) = X := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp [leftBits, rightBits, appendBits]
def LA2_e (a b : ℕ) : Bits a × Bits b ≃ Bits (a + b) where
  toFun q := appendBits q.1 q.2
  invFun X := (leftBits X, rightBits X)
  left_inv q := by simp [LA2_left_append, LA2_right_append]
  right_inv X := LA2_append_split X
theorem LA2_trace_reindex {a b : ℕ} (M : Matrix (Bits a × Bits b) (Bits a × Bits b) ℂ)
    (ρ : Matrix (Bits (a + b)) (Bits (a + b)) ℂ) :
    (M.submatrix (LA2_e a b).symm (LA2_e a b).symm * ρ).trace =
      (M * ρ.submatrix (LA2_e a b) (LA2_e a b)).trace := by
  simp only [trace, diag, mul_apply, submatrix_apply]
  rw [← Equiv.sum_comp (LA2_e a b)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Equiv.sum_comp (LA2_e a b)]
  simp
theorem LA2_joint_eq (p : Bits D.serialBits) (r : ℕ) (ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ) :
    D.jointAcceptance p r ρ =
      ((D.verifyEffect p r ⊗ₖ D.verifyEffect p r) * ρ.submatrix (LA2_e n n) (LA2_e n n)).trace.re := by
  rw [← LA2_trace_reindex]
  rfl
theorem LA2_marg_eq (E : Matrix (Bits n) (Bits n) ℂ) (ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ) :
    (E * firstMarginal ρ).trace =
      ((E ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ)) * ρ.submatrix (LA2_e n n) (LA2_e n n)).trace := by
  simp only [trace, diag, mul_apply, firstMarginal, submatrix_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  rfl
theorem LA2_trace_im {α : Type} [Fintype α] {A B : Matrix α α ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A * B).trace.im = 0 := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp h
theorem LA2_main (p : Bits D.serialBits) (r : ℕ) :
    (∀ ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ, ρ.PosSemidef →
      0 ≤ D.jointAcceptance p r ρ ∧
      D.jointAcceptance p r ρ ≤ D.acceptance p r (firstMarginal ρ)) ∧
    (∀ σ τ : Matrix (Bits n) (Bits n) ℂ, σ.IsHermitian → τ.IsHermitian →
      D.jointAcceptance p r (kronSplit σ τ) = D.acceptance p r σ * D.acceptance p r τ) := by
  set E := D.verifyEffect p r with hE
  have hEpsd : E.PosSemidef := LA2_effect_psd D p r
  have h1E : (1 - E).PosSemidef := LA2_one_sub_effect_psd D p r
  refine ⟨fun ρ hρ => ?_, fun σ τ hσ hτ => ?_⟩
  · have hρ' : (ρ.submatrix (LA2_e n n) (LA2_e n n)).PosSemidef := hρ.submatrix _
    refine ⟨?_, ?_⟩
    · rw [LA2_joint_eq]
      exact (Complex.le_def.mp (LA2_trace_mul_nonneg (hEpsd.kronecker hEpsd) hρ')).1
    · rw [LA2_joint_eq]
      unfold FiniteScheme.acceptance born
      rw [LA2_marg_eq]
      have hk : E ⊗ₖ (1 : Matrix (Bits n) (Bits n) ℂ) = E ⊗ₖ E + E ⊗ₖ (1 - E) := by
        ext a b; simp [kroneckerMap_apply, mul_sub]
      rw [hk, add_mul, trace_add, Complex.add_re]
      have := (Complex.le_def.mp (LA2_trace_mul_nonneg (hEpsd.kronecker h1E) hρ')).1
      simp only [Complex.zero_re] at this
      linarith
  · rw [LA2_joint_eq]
    have hks : (kronSplit σ τ).submatrix (LA2_e n n) (LA2_e n n) = σ ⊗ₖ τ := by
      ext a b; simp [kronSplit, LA2_e, LA2_left_append, LA2_right_append, kroneckerMap_apply]
    rw [hks, ← mul_kronecker_mul, trace_kronecker, Complex.mul_re,
      LA2_trace_im hEpsd.1 hσ, LA2_trace_im hEpsd.1 hτ, mul_zero, sub_zero]
    rfl
end InvariantMoneySecurity.Decomposition.LA2
open InvariantMoneySecurity.Decomposition in
theorem InvariantMoneySecurity.Decomposition.Infra.joint_acceptance_facts {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (r : ℕ) :
    (∀ ρ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ, ρ.PosSemidef →
      0 ≤ D.jointAcceptance p r ρ ∧
      D.jointAcceptance p r ρ ≤ D.acceptance p r (firstMarginal ρ)) ∧
    (∀ σ τ : Matrix (Bits n) (Bits n) ℂ, σ.IsHermitian → τ.IsHermitian →
      D.jointAcceptance p r (kronSplit σ τ) = D.acceptance p r σ * D.acceptance p r τ) :=
  InvariantMoneySecurity.Decomposition.LA2.LA2_main D p r
set_option autoImplicit false
open scoped ComplexOrder
open Classical
namespace InvariantMoneySecurity.Decomposition
namespace LA3
variable {n : ℕ} (D : FiniteScheme n)
theorem G_apply (x y : Bits n) :
    D.groundProjector x y = if x = y then (if x ∈ D.ground then 1 else 0) else 0 := by
  unfold FiniteScheme.groundProjector
  rw [Matrix.diagonal_apply]
theorem P_apply (j : Fin D.moveCount) (y x : Bits n) :
    D.moveOperator j y x =
      if h : x ∈ D.ground then if (D.move j ⟨x, h⟩).val = y then 1 else 0 else 0 := rfl
theorem G_herm : D.groundProjector.conjTranspose = D.groundProjector := by
  ext x y
  simp only [Matrix.conjTranspose_apply, G_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp
theorem G_mul_G : D.groundProjector * D.groundProjector = D.groundProjector := by
  unfold FiniteScheme.groundProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> simp
theorem G_mul_P (j : Fin D.moveCount) : D.groundProjector * D.moveOperator j = D.moveOperator j := by
  ext y x
  unfold FiniteScheme.groundProjector
  rw [Matrix.diagonal_mul, P_apply]
  by_cases hx : x ∈ D.ground
  · rw [dif_pos hx]
    by_cases hy : (D.move j ⟨x, hx⟩).val = y
    · subst hy; simp [(D.move j ⟨x, hx⟩).property]
    · simp [hy]
  · simp [hx]
theorem P_mul_G (j : Fin D.moveCount) : D.moveOperator j * D.groundProjector = D.moveOperator j := by
  ext y x
  unfold FiniteScheme.groundProjector
  rw [Matrix.mul_diagonal, P_apply]
  by_cases hx : x ∈ D.ground <;> simp [hx]
theorem PH_apply (j : Fin D.moveCount) (y x : Bits n) :
    (D.moveOperator j).conjTranspose y x =
      if h : y ∈ D.ground then if (D.move j ⟨y, h⟩).val = x then 1 else 0 else 0 := by
  rw [Matrix.conjTranspose_apply, P_apply]
  split_ifs <;> simp
theorem PH_eq (j : Fin D.moveCount) :
    (D.moveOperator j).conjTranspose = D.moveOperator (D.inverseIndex j) := by
  ext y x
  rw [PH_apply, P_apply, D.inverse_eq]
  by_cases hy : y ∈ D.ground
  · by_cases hx : x ∈ D.ground
    · rw [dif_pos hy, dif_pos hx]
      have : (D.move j ⟨y, hy⟩).val = x ↔ ((D.move j).symm ⟨x, hx⟩).val = y := by
        constructor
        · intro h
          have h' : D.move j ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext h
          rw [← h']; simp
        · intro h
          have h' : (D.move j).symm ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext h
          rw [← h']; simp
      by_cases h1 : (D.move j ⟨y, hy⟩).val = x
      · rw [if_pos h1, if_pos (this.mp h1)]
      · rw [if_neg h1, if_neg (fun h => h1 (this.mpr h))]
    · rw [dif_pos hy, dif_neg hx]
      have : (D.move j ⟨y, hy⟩).val ≠ x := fun h => hx (h ▸ (D.move j ⟨y, hy⟩).property)
      rw [if_neg this]
  · rw [dif_neg hy]
    by_cases hx : x ∈ D.ground
    · rw [dif_pos hx]
      have : ((D.move j).symm ⟨x, hx⟩).val ≠ y := fun h => hy (h ▸ ((D.move j).symm ⟨x, hx⟩).property)
      rw [if_neg this]
    · rw [dif_neg hx]
theorem PH_mul_P (j : Fin D.moveCount) :
    (D.moveOperator j).conjTranspose * D.moveOperator j = D.groundProjector := by
  ext x z
  rw [Matrix.mul_apply, G_apply]
  simp_rw [PH_apply, P_apply]
  by_cases hx : x ∈ D.ground
  · by_cases hz : z ∈ D.ground
    · simp only [dif_pos hx, dif_pos hz]
      rw [Finset.sum_eq_single (D.move j ⟨x, hx⟩).val]
      · by_cases hxz : x = z
        · subst hxz; simp [hx]
        · have : (D.move j ⟨z, hz⟩).val ≠ (D.move j ⟨x, hx⟩).val := by
            intro h
            have := (D.move j).injective (Subtype.ext h)
            exact hxz (congrArg Subtype.val this).symm
          simp [hxz, this]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · have hxz : x ≠ z := fun h => hz (h ▸ hx)
      simp [hz, hxz]
  · have hxz : ¬ (x = z ∧ x ∈ D.ground) := fun h => hx h.2
    simp [hx]
theorem sum_PH : (∑ j, D.moveOperator j).conjTranspose = ∑ j, D.moveOperator j := by
  rw [Matrix.conjTranspose_sum]
  simp_rw [PH_eq]
  exact Equiv.sum_comp D.inverseIndex (fun j => D.moveOperator j)
theorem m_pos : (0 : ℝ) < D.moveCount := by exact_mod_cast D.moves_nonempty
theorem walk_herm : D.walk.IsHermitian := by
  unfold Matrix.IsHermitian FiniteScheme.walk
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, G_herm,
    sum_PH]
  congr 1
  · simp
  · congr 1; simp
theorem GP_sq (j : Fin D.moveCount) :
    (D.groundProjector + D.moveOperator j).conjTranspose * (D.groundProjector + D.moveOperator j) =
      (2 : ℂ) • D.groundProjector + D.moveOperator j + (D.moveOperator j).conjTranspose := by
  rw [Matrix.conjTranspose_add, G_herm, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, G_mul_G,
    G_mul_P, PH_mul_P]
  have : (D.moveOperator j).conjTranspose * D.groundProjector = (D.moveOperator j).conjTranspose := by
    conv_lhs => rw [← G_herm D]
    rw [← Matrix.conjTranspose_mul, G_mul_P]
  rw [this, two_smul]; abel
theorem GmP_sq (j : Fin D.moveCount) :
    (D.groundProjector - D.moveOperator j).conjTranspose * (D.groundProjector - D.moveOperator j) =
      (2 : ℂ) • D.groundProjector - D.moveOperator j - (D.moveOperator j).conjTranspose := by
  rw [Matrix.conjTranspose_sub, G_herm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G_mul_G,
    G_mul_P, PH_mul_P]
  have : (D.moveOperator j).conjTranspose * D.groundProjector = (D.moveOperator j).conjTranspose := by
    conv_lhs => rw [← G_herm D]
    rw [← Matrix.conjTranspose_mul, G_mul_P]
  rw [this, two_smul]; abel
theorem walk_eq_sum : D.walk = ((4 * D.moveCount : ℂ)⁻¹) •
    ∑ j, (D.groundProjector + D.moveOperator j).conjTranspose *
      (D.groundProjector + D.moveOperator j) := by
  simp_rw [GP_sq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Matrix.conjTranspose_sum, sum_PH]
  have hm : (D.moveCount : ℂ) ≠ 0 := by exact_mod_cast D.moves_nonempty.ne'
  unfold FiniteScheme.walk
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]
  field_simp
  ring
theorem one_sub_walk_eq : 1 - D.walk = (1 - D.groundProjector) + ((4 * D.moveCount : ℂ)⁻¹) •
    ∑ j, (D.groundProjector - D.moveOperator j).conjTranspose *
      (D.groundProjector - D.moveOperator j) := by
  simp_rw [GmP_sq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Matrix.conjTranspose_sum, sum_PH]
  have hm : (D.moveCount : ℂ) ≠ 0 := by exact_mod_cast D.moves_nonempty.ne'
  unfold FiniteScheme.walk
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
  simp only [nsmul_eq_mul]
  field_simp
  ring
theorem inv4m_nonneg : (0 : ℂ) ≤ ((4 * D.moveCount : ℂ)⁻¹) := by
  have : ((4 * D.moveCount : ℂ)⁻¹) = (((4 * D.moveCount : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  exact_mod_cast (inv_nonneg.mpr (by positivity))
theorem walk_psd : D.walk.PosSemidef := by
  rw [walk_eq_sum]
  refine Matrix.PosSemidef.smul ?_ (inv4m_nonneg D)
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)
theorem one_sub_G_psd : (1 - D.groundProjector).PosSemidef := by
  have : 1 - D.groundProjector = Matrix.diagonal (fun x => if x ∈ D.ground then 0 else 1) := by
    ext x y
    rw [Matrix.sub_apply, G_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; split_ifs <;> simp
    · simp [h]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro x; split_ifs <;> simp
theorem one_sub_walk_psd : (1 - D.walk).PosSemidef := by
  rw [one_sub_walk_eq]
  refine (one_sub_G_psd D).add (Matrix.PosSemidef.smul ?_ (inv4m_nonneg D))
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)
theorem reaches_symm {a b : D.Object} (h : D.Reaches a b) : D.Reaches b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨j, hj⟩ := hbc
    refine Relation.ReflTransGen.head ⟨D.inverseIndex j, ?_⟩ ih
    rw [D.inverse_eq, ← hj]; simp
theorem reaches_step (j : Fin D.moveCount) (a : D.Object) : D.Reaches a (D.move j a) :=
  Relation.ReflTransGen.single ⟨j, rfl⟩
theorem invariant_reaches {a b : D.Object} (h : D.Reaches a b) : D.invariant a = D.invariant b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨j, hj⟩ := hbc
    rw [ih, ← hj, D.invariant_move]
theorem mem_orbit (a : D.Object) (y : Bits n) :
    y ∈ D.orbit a ↔ ∃ hy : y ∈ D.ground, D.Reaches a ⟨y, hy⟩ := by
  unfold FiniteScheme.orbit
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hy, h⟩; exact ⟨hy, hy, h⟩
theorem orbit_eq {a b : D.Object} (h : D.Reaches a b) : D.orbit a = D.orbit b := by
  ext y
  simp only [mem_orbit]
  constructor
  · rintro ⟨hy, h'⟩; exact ⟨hy, (reaches_symm D h).trans h'⟩
  · rintro ⟨hy, h'⟩; exact ⟨hy, h.trans h'⟩
theorem card_orbit_pos (a : D.Object) : 0 < (D.orbit a).card :=
  Finset.card_pos.mpr ⟨a.val, (mem_orbit D a a.val).mpr ⟨a.property, Relation.ReflTransGen.refl⟩⟩
theorem F_apply_mem (x : Bits n) (hx : x ∈ D.ground) (y : Bits n) :
    D.fixedProjector x y =
      if y ∈ D.orbit ⟨x, hx⟩ then ((D.orbit ⟨x, hx⟩).card : ℂ)⁻¹ else 0 := by
  unfold FiniteScheme.fixedProjector
  rw [dif_pos hx]
  by_cases hy : y ∈ D.ground
  · rw [dif_pos hy]
    by_cases hr : D.Reaches ⟨x, hx⟩ ⟨y, hy⟩
    · rw [if_pos hr, if_pos ((mem_orbit D _ y).mpr ⟨hy, hr⟩)]
    · rw [if_neg hr, if_neg]
      rintro h; obtain ⟨hy', h'⟩ := (mem_orbit D _ y).mp h; exact hr h'
  · rw [dif_neg hy, if_neg]
    rintro h; obtain ⟨hy', _⟩ := (mem_orbit D _ y).mp h; exact hy hy'
theorem F_apply_left (x : Bits n) (hx : x ∉ D.ground) (y : Bits n) : D.fixedProjector x y = 0 := by
  unfold FiniteScheme.fixedProjector; rw [dif_neg hx]
theorem F_apply_right (x y : Bits n) (hy : y ∉ D.ground) : D.fixedProjector x y = 0 := by
  unfold FiniteScheme.fixedProjector; split_ifs <;> rfl
theorem F_row_eq (x : Bits n) (hx : x ∈ D.ground) (y : Bits n) (hy : y ∈ D.ground)
    (h : D.Reaches ⟨x, hx⟩ ⟨y, hy⟩) (z : Bits n) :
    D.fixedProjector y z = D.fixedProjector x z := by
  rw [F_apply_mem D y hy, F_apply_mem D x hx, orbit_eq D (reaches_symm D h)]
theorem F_herm : D.fixedProjector.conjTranspose = D.fixedProjector := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases hx : x ∈ D.ground
  · by_cases hy : y ∈ D.ground
    · rw [F_apply_mem D y hy, F_apply_mem D x hx]
      by_cases hr : D.Reaches ⟨x, hx⟩ ⟨y, hy⟩
      · rw [if_pos ((mem_orbit D _ y).mpr ⟨hy, hr⟩),
          if_pos ((mem_orbit D _ x).mpr ⟨hx, reaches_symm D hr⟩), orbit_eq D hr]
        simp
      · have h1 : y ∉ D.orbit ⟨x, hx⟩ := by
          rintro h; obtain ⟨_, h'⟩ := (mem_orbit D _ y).mp h; exact hr h'
        have h2 : x ∉ D.orbit ⟨y, hy⟩ := by
          rintro h; obtain ⟨_, h'⟩ := (mem_orbit D _ x).mp h; exact hr (reaches_symm D h')
        rw [if_neg h1, if_neg h2]; simp
    · rw [F_apply_left D y hy, F_apply_right D x y hy]; simp
  · rw [F_apply_right D y x hx, F_apply_left D x hx]; simp
theorem F_mul_F : D.fixedProjector * D.fixedProjector = D.fixedProjector := by
  ext x z
  rw [Matrix.mul_apply]
  by_cases hx : x ∈ D.ground
  · simp_rw [F_apply_mem D x hx, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have : ∀ y ∈ D.orbit ⟨x, hx⟩, ((D.orbit ⟨x, hx⟩).card : ℂ)⁻¹ * D.fixedProjector y z =
        ((D.orbit ⟨x, hx⟩).card : ℂ)⁻¹ * D.fixedProjector x z := by
      intro y hy
      obtain ⟨hy', hr⟩ := (mem_orbit D _ y).mp hy
      rw [F_row_eq D x hx y hy' hr]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀, one_mul, F_apply_mem D x hx]
    exact_mod_cast (card_orbit_pos D _).ne'
  · simp [F_apply_left D x hx]
theorem F_mul_P (j : Fin D.moveCount) : D.fixedProjector * D.moveOperator j = D.fixedProjector := by
  ext x z
  rw [Matrix.mul_apply]
  simp_rw [P_apply]
  by_cases hz : z ∈ D.ground
  · simp only [dif_pos hz]
    rw [Finset.sum_eq_single (D.move j ⟨z, hz⟩).val]
    · rw [if_pos rfl, mul_one]
      by_cases hx : x ∈ D.ground
      · rw [F_apply_mem D x hx, F_apply_mem D x hx]
        have : (D.move j ⟨z, hz⟩).val ∈ D.orbit ⟨x, hx⟩ ↔ z ∈ D.orbit ⟨x, hx⟩ := by
          simp only [mem_orbit]
          constructor
          · rintro ⟨_, h⟩
            exact ⟨hz, h.trans (reaches_symm D (reaches_step D j ⟨z, hz⟩))⟩
          · rintro ⟨_, h⟩
            exact ⟨(D.move j ⟨z, hz⟩).property, h.trans (reaches_step D j ⟨z, hz⟩)⟩
        by_cases hm : z ∈ D.orbit ⟨x, hx⟩
        · rw [if_pos (this.mpr hm), if_pos hm]
        · rw [if_neg (fun h => hm (this.mp h)), if_neg hm]
      · rw [F_apply_left D x hx, F_apply_left D x hx]
    · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  · simp [hz, F_apply_right D x z hz]
theorem F_mul_G : D.fixedProjector * D.groundProjector = D.fixedProjector := by
  ext x z
  unfold FiniteScheme.groundProjector
  rw [Matrix.mul_diagonal]
  by_cases hz : z ∈ D.ground
  · simp [hz]
  · simp [hz, F_apply_right D x z hz]
theorem G_mul_F : D.groundProjector * D.fixedProjector = D.fixedProjector := by
  have := congrArg Matrix.conjTranspose (F_mul_G D)
  rwa [Matrix.conjTranspose_mul, F_herm, G_herm] at this
theorem F_mul_W : D.fixedProjector * D.walk = D.fixedProjector := by
  unfold FiniteScheme.walk
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, F_mul_G]
  simp_rw [F_mul_P]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hm : (D.moveCount : ℂ) ≠ 0 := by exact_mod_cast D.moves_nonempty.ne'
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm, one_smul, ← two_smul ℂ, smul_smul]
  norm_num
theorem W_mul_F : D.walk * D.fixedProjector = D.fixedProjector := by
  have := congrArg Matrix.conjTranspose (F_mul_W D)
  rwa [Matrix.conjTranspose_mul, F_herm, (walk_herm D).eq] at this
theorem Pi_apply (p : Bits D.serialBits) (x y : Bits n) :
    D.serialProjector p x y = if x = y then (if x ∈ D.level p then 1 else 0) else 0 := by
  unfold FiniteScheme.serialProjector
  rw [Matrix.diagonal_apply]
theorem level_sub (p : Bits D.serialBits) (x : Bits n) (h : x ∈ D.level p) : x ∈ D.ground := by
  unfold FiniteScheme.level at h; exact (Finset.mem_filter.mp h).1
theorem Pi_herm (p : Bits D.serialBits) : (D.serialProjector p).conjTranspose = D.serialProjector p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, Pi_apply]
  by_cases h : x = y
  · subst h; split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp
theorem Pi_mul_Pi (p : Bits D.serialBits) : D.serialProjector p * D.serialProjector p = D.serialProjector p := by
  unfold FiniteScheme.serialProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x; split_ifs <;> simp
theorem Pi_mul_G (p : Bits D.serialBits) : D.serialProjector p * D.groundProjector = D.serialProjector p := by
  unfold FiniteScheme.serialProjector FiniteScheme.groundProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  by_cases h : x ∈ D.level p
  · simp [h, level_sub D p x h]
  · simp [h]
theorem G_mul_Pi (p : Bits D.serialBits) : D.groundProjector * D.serialProjector p = D.serialProjector p := by
  have := congrArg Matrix.conjTranspose (Pi_mul_G D p)
  rwa [Matrix.conjTranspose_mul, Pi_herm, G_herm] at this
theorem Pi_mul_F (p : Bits D.serialBits) :
    D.serialProjector p * D.fixedProjector = D.fixedProjector * D.serialProjector p := by
  ext x y
  unfold FiniteScheme.serialProjector
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hx : x ∈ D.ground
  · rw [F_apply_mem D x hx]
    by_cases hy : y ∈ D.orbit ⟨x, hx⟩
    · obtain ⟨hy', hr⟩ := (mem_orbit D _ y).mp hy
      have hinv := invariant_reaches D hr
      have : x ∈ D.level p ↔ y ∈ D.level p := by
        unfold FiniteScheme.level
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨_, _, h⟩; exact ⟨hy', hy', by rw [← hinv]; exact h⟩
        · rintro ⟨_, _, h⟩; exact ⟨hx, hx, by rw [hinv]; exact h⟩
      by_cases hl : x ∈ D.level p
      · rw [if_pos hl, if_pos (this.mp hl)]; ring
      · rw [if_neg hl, if_neg (fun h => hl (this.mpr h))]; ring
    · simp [hy]
  · simp [F_apply_left D x hx]
noncomputable def Aop : Matrix (Bits n) (Bits n) ℂ := D.walk - D.fixedProjector
noncomputable def Pop : Matrix (Bits n) (Bits n) ℂ := D.groundProjector - D.fixedProjector
theorem G_mul_W : D.groundProjector * D.walk = D.walk := by
  unfold FiniteScheme.walk
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, G_mul_G]
  simp_rw [G_mul_P]
theorem Aop_herm : (Aop D).IsHermitian := by
  unfold Aop Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, (walk_herm D).eq, F_herm]
theorem Pop_herm : (Pop D).IsHermitian := by
  unfold Pop Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, G_herm, F_herm]
theorem Wpow_mul_F (k : ℕ) : D.walk ^ k * D.fixedProjector = D.fixedProjector := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_assoc, W_mul_F, ih]
theorem F_mul_Wpow (k : ℕ) : D.fixedProjector * D.walk ^ k = D.fixedProjector := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, F_mul_W]
theorem Aop_pow (k : ℕ) (hk : 1 ≤ k) : (Aop D) ^ k = D.walk ^ k - D.fixedProjector := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [Aop]
    · rw [pow_succ, ih h, Aop, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Wpow_mul_F,
        F_mul_W, F_mul_F, pow_succ]
      abel
theorem Pop_mul_Aop : Pop D * Aop D = Aop D := by
  unfold Pop Aop
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G_mul_W, G_mul_F, F_mul_W, F_mul_F]
  abel
theorem Pop_mul_Pop : Pop D * Pop D = Pop D := by
  unfold Pop
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, G_mul_G, G_mul_F, F_mul_G, F_mul_F]
  abel
theorem F_mul_Pop : D.fixedProjector * Pop D = 0 := by
  unfold Pop
  rw [Matrix.mul_sub, F_mul_G, F_mul_F, sub_self]
theorem eig_bounds (v : Bits n → ℂ) (hv0 : v ≠ 0) (t : ℝ) (hv : D.walk.mulVec v = (t : ℂ) • v) :
    0 ≤ t ∧ t ≤ 1 := by
  have hs := (Matrix.dotProduct_star_self_pos_iff (v := v)).mpr hv0
  rw [Complex.lt_def] at hs
  obtain ⟨hsre, hsim⟩ := hs
  simp only [Complex.zero_re, Complex.zero_im] at hsre hsim
  have h1 := (walk_psd D).re_dotProduct_nonneg v
  have h2 := (one_sub_walk_psd D).re_dotProduct_nonneg v
  rw [hv, dotProduct_smul] at h1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hv, dotProduct_sub, dotProduct_smul] at h2
  simp only [RCLike.re_to_complex, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.sub_re] at h1 h2
  rw [← hsim] at h1 h2
  constructor
  · nlinarith
  · nlinarith
theorem S_bdd : BddAbove (insert 0 D.nonfixedEigenvalues) := by
  refine ⟨1, ?_⟩
  rintro t ht
  rcases Set.mem_insert_iff.mp ht with h | h
  · rw [h]; norm_num
  · obtain ⟨v, hv0, _, _, hv⟩ := h
    exact (eig_bounds D v hv0 t hv).2
theorem Aop_spec : Aop D = ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) *
    Matrix.diagonal (fun i => ((Aop_herm D).eigenvalues i : ℂ)) *
    star ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) := by
  conv_lhs => rw [(Aop_herm D).spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]
  rfl
theorem col_eigen (i : Bits n) :
    (Aop D).mulVec (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) =
      ((Aop_herm D).eigenvalues i : ℂ) •
        (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) := by
  set U : Matrix (Bits n) (Bits n) ℂ := ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ)
  have hAU : Aop D * U = U * Matrix.diagonal (fun i => ((Aop_herm D).eigenvalues i : ℂ)) := by
    conv_lhs => rw [Aop_spec D]
    rw [mul_assoc, Unitary.coe_star_mul_self, mul_one]
  funext x
  have := congrFun (congrFun hAU x) i
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at this
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [this, mul_comm]
theorem col_ne_zero (i : Bits n) :
    (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (Unitary.coe_star_mul_self (Aop_herm D).eigenvectorUnitary) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have : ∀ x, ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i = 0 :=
    fun x => congrFun h x
  rw [Finset.sum_eq_zero (fun x _ => by rw [Matrix.star_apply, this x]; simp)] at h1
  exact zero_ne_one h1
theorem col_facts (i : Bits n) (hi : (Aop_herm D).eigenvalues i ≠ 0) :
    (Pop D).mulVec (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) =
      (fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i) ∧
    (Aop_herm D).eigenvalues i ∈ D.nonfixedEigenvalues := by
  set v : Bits n → ℂ := fun x => ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ) x i
  set t := (Aop_herm D).eigenvalues i
  have hAv : (Aop D).mulVec v = (t : ℂ) • v := col_eigen D i
  have ht : (t : ℂ) ≠ 0 := by exact_mod_cast hi
  have hv_eq : v = (t : ℂ)⁻¹ • (Aop D).mulVec v := by
    rw [hAv, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hP : (Pop D).mulVec v = v := by
    conv_lhs => rw [hv_eq]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pop_mul_Aop, ← hv_eq]
  have hF : D.fixedProjector.mulVec v = 0 := by
    rw [← hP, Matrix.mulVec_mulVec, F_mul_Pop, Matrix.zero_mulVec]
  refine ⟨hP, v, col_ne_zero D i, ?_, hF, ?_⟩
  · intro x hx
    have h1 := congrFun hP x
    rw [Pop, Matrix.sub_mulVec, hF, sub_zero] at h1
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, G_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]
  · have : D.walk = Aop D + D.fixedProjector := by unfold Aop; abel
    rw [this, Matrix.add_mulVec, hAv, hF, add_zero]
noncomputable abbrev Uop : Matrix (Bits n) (Bits n) ℂ :=
  ((Aop_herm D).eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ)
noncomputable abbrev lam (i : Bits n) : ℝ := (Aop_herm D).eigenvalues i
theorem U_star_U : star (Uop D) * Uop D = 1 := Unitary.coe_star_mul_self _
theorem U_U_star : Uop D * star (Uop D) = 1 := Unitary.coe_mul_star_self _
theorem conj_mul (d e : Bits n → ℂ) :
    (Uop D * Matrix.diagonal d * star (Uop D)) * (Uop D * Matrix.diagonal e * star (Uop D)) =
      Uop D * Matrix.diagonal (fun i => d i * e i) * star (Uop D) := by
  calc _ = Uop D * Matrix.diagonal d * (star (Uop D) * Uop D) * Matrix.diagonal e * star (Uop D) := by
          simp only [mul_assoc]
    _ = _ := by rw [U_star_U, mul_one, mul_assoc (Uop D), Matrix.diagonal_mul_diagonal]
theorem Aop_pow_spec (k : ℕ) :
    (Aop D) ^ k = Uop D * Matrix.diagonal (fun i => ((lam D i : ℂ)) ^ k) * star (Uop D) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    rw [show (Matrix.diagonal fun _ : Bits n => (1 : ℂ)) = 1 from rfl, mul_one, U_U_star]
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rw [Aop_spec D]
    rw [conj_mul]
    simp only [pow_succ]
theorem conj_psd (d : Bits n → ℂ) (hd : ∀ i, 0 ≤ d i) :
    (Uop D * Matrix.diagonal d * star (Uop D)).PosSemidef := by
  have := (Matrix.posSemidef_diagonal_iff.mpr hd).mul_mul_conjTranspose_same (Uop D)
  rwa [← Matrix.star_eq_conjTranspose] at this
noncomputable abbrev dq (i : Bits n) : ℂ := if lam D i = 0 then 0 else 1
noncomputable abbrev Qop : Matrix (Bits n) (Bits n) ℂ :=
  Uop D * Matrix.diagonal (dq D) * star (Uop D)
theorem Pop_mul_Udq : Pop D * (Uop D * Matrix.diagonal (dq D)) = Uop D * Matrix.diagonal (dq D) := by
  ext x i
  rw [← mul_assoc, Matrix.mul_diagonal, Matrix.mul_diagonal]
  by_cases hi : lam D i = 0
  · simp [dq, hi]
  · have h := congrFun (col_facts D i hi).1 x
    simp only [Matrix.mulVec, dotProduct] at h
    rw [Matrix.mul_apply, h]
theorem Pop_mul_Q : Pop D * Qop D = Qop D := by
  unfold Qop
  rw [← mul_assoc, Pop_mul_Udq]
theorem Q_herm : (Qop D).conjTranspose = Qop D := by
  unfold Qop
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, mul_assoc]
  congr 1; congr 1; congr 1
  funext i
  show star (dq D i) = dq D i
  unfold dq; split_ifs <;> simp
theorem Q_mul_Pop : Qop D * Pop D = Qop D := by
  have := congrArg Matrix.conjTranspose (Pop_mul_Q D)
  rwa [Matrix.conjTranspose_mul, Q_herm, (Pop_herm D).eq] at this
theorem one_sub_Q_psd : (1 - Qop D).PosSemidef := by
  have : 1 - Qop D = Uop D * Matrix.diagonal (fun i => 1 - dq D i) * star (Uop D) := by
    unfold Qop
    rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, ← U_U_star D, Matrix.diagonal_one,
      mul_one]
  rw [this]
  refine conj_psd D _ (fun i => ?_)
  simp only [dq]; split_ifs <;> simp
theorem Pop_sub_Q_psd : (Pop D - Qop D).PosSemidef := by
  have h : Pop D - Qop D = (Pop D).conjTranspose * (1 - Qop D) * Pop D := by
    rw [(Pop_herm D).eq, Matrix.mul_sub, Matrix.sub_mul, mul_one, Pop_mul_Pop, Pop_mul_Q, Q_mul_Pop]
  rw [h]
  exact (one_sub_Q_psd D).conjTranspose_mul_mul_same _
noncomputable abbrev sgap : ℝ := sSup (insert 0 D.nonfixedEigenvalues)
theorem sgap_nonneg : 0 ≤ sgap D := le_csSup (S_bdd D) (Set.mem_insert 0 _)
theorem lam_bounds (i : Bits n) (hi : lam D i ≠ 0) : 0 ≤ lam D i ∧ lam D i ≤ sgap D := by
  have hmem := (col_facts D i hi).2
  refine ⟨?_, le_csSup (S_bdd D) (Set.mem_insert_of_mem 0 hmem)⟩
  obtain ⟨v, hv0, _, _, hv⟩ := hmem
  exact (eig_bounds D v hv0 _ hv).1
theorem Apow_psd (r : ℕ) : ((Aop D) ^ (2 * r)).PosSemidef := by
  have h : (Aop D) ^ (2 * r) = ((Aop D) ^ r).conjTranspose * (Aop D) ^ r := by
    rw [Matrix.conjTranspose_pow, (Aop_herm D).eq, ← pow_add]; ring_nf
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self _
theorem main_bound (r : ℕ) (hr : 1 ≤ r) :
    (((sgap D ^ (2 * r) : ℝ) : ℂ) • Pop D - (Aop D) ^ (2 * r)).PosSemidef := by
  set c : ℝ := sgap D ^ (2 * r)
  have hc : 0 ≤ c := pow_nonneg (sgap_nonneg D) _
  have hcC : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  have h2 : ((c : ℂ) • Qop D - (Aop D) ^ (2 * r)) =
      Uop D * Matrix.diagonal (fun i => (((if lam D i = 0 then 0 else c - lam D i ^ (2 * r)) : ℝ) : ℂ))
        * star (Uop D) := by
    have e1 : (c : ℂ) • Qop D =
        Uop D * Matrix.diagonal (fun i => (c : ℂ) * dq D i) * star (Uop D) := by
      unfold Qop
      rw [show (fun i => (c : ℂ) * dq D i) = (c : ℂ) • dq D from rfl, Matrix.diagonal_smul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [e1, Aop_pow_spec, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 1; congr 1; congr 1; funext i
    simp only [dq]
    by_cases hi : lam D i = 0
    · rw [if_pos hi, if_pos hi, hi]
      have : 2 * r ≠ 0 := by omega
      simp [this]
    · rw [if_neg hi, if_neg hi]; push_cast; ring
  have h3 : (c : ℂ) • Pop D - (Aop D) ^ (2 * r) =
      (c : ℂ) • (Pop D - Qop D) + ((c : ℂ) • Qop D - (Aop D) ^ (2 * r)) := by
    rw [smul_sub]; abel
  rw [h3, h2]
  refine ((Pop_sub_Q_psd D).smul hcC).add (conj_psd D _ (fun i => ?_))
  have : (0 : ℝ) ≤ (if lam D i = 0 then 0 else c - lam D i ^ (2 * r)) := by
    split_ifs with hi
    · rfl
    · obtain ⟨h0, h1⟩ := lam_bounds D i hi
      have := pow_le_pow_left₀ h0 h1 (2 * r)
      linarith
  exact_mod_cast this
theorem trace_mul_nonneg {X ρ : Matrix (Bits n) (Bits n) ℂ} (hX : X.PosSemidef)
    (hρ : ρ.PosSemidef) : 0 ≤ ((X * ρ).trace).re := by
  obtain ⟨V, μ, hspec, hμ⟩ : ∃ (V : Matrix (Bits n) (Bits n) ℂ) (μ : Bits n → ℂ),
      ρ = V * Matrix.diagonal μ * star V ∧ ∀ i, 0 ≤ μ i := by
    refine ⟨(hρ.1.eigenvectorUnitary : Matrix (Bits n) (Bits n) ℂ),
      fun i => (hρ.1.eigenvalues i : ℂ), ?_, fun i => ?_⟩
    · conv_lhs => rw [hρ.1.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
      rfl
    · show (0 : ℂ) ≤ ((hρ.1.eigenvalues i : ℝ) : ℂ)
      exact_mod_cast hρ.eigenvalues_nonneg i
  have ht : (X * ρ).trace = ((star V * X * V) * Matrix.diagonal μ).trace := by
    rw [hspec, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc]
  have hpsd : (star V * X * V).PosSemidef := by
    have := hX.conjTranspose_mul_mul_same V
    rwa [← Matrix.star_eq_conjTranspose] at this
  have h0 : 0 ≤ (X * ρ).trace := by
    rw [ht, Matrix.trace]
    apply Finset.sum_nonneg
    intro i _
    simp only [Matrix.diag, Matrix.mul_diagonal]
    exact mul_nonneg hpsd.diag_nonneg (hμ i)
  exact (Complex.nonneg_iff.mp h0).1
theorem one_sub_Pi_psd (p : Bits D.serialBits) : (1 - D.serialProjector p).PosSemidef := by
  have : 1 - D.serialProjector p = Matrix.diagonal (fun x => if x ∈ D.level p then 0 else 1) := by
    ext x y
    rw [Matrix.sub_apply, Pi_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst h; split_ifs <;> simp
    · simp [h]
  rw [this, Matrix.posSemidef_diagonal_iff]
  intro x; split_ifs <;> simp
theorem Pi_conj_psd (p : Bits D.serialBits) {Z : Matrix (Bits n) (Bits n) ℂ} (hZ : Z.PosSemidef) :
    (D.serialProjector p * Z * D.serialProjector p).PosSemidef := by
  have := hZ.conjTranspose_mul_mul_same (D.serialProjector p)
  rwa [Pi_herm] at this
theorem gap_eq : 1 - D.gap = sgap D := by unfold FiniteScheme.gap; ring
theorem lemma34 (p : Bits D.serialBits) (r : ℕ) (hr : 1 ≤ r)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    D.acceptedWeight p ρ ≤ D.acceptance p r ρ ∧
    D.acceptance p r ρ ≤ D.acceptedWeight p ρ +
      (1 - D.acceptedWeight p ρ) * (1 - D.gap) ^ (2 * r) := by
  set S := D.serialProjector p with hS
  set F := D.fixedProjector with hF
  set X := S * Aop D ^ (2 * r) * S with hX
  set c : ℝ := sgap D ^ (2 * r) with hcdef
  have hc : 0 ≤ c := pow_nonneg (sgap_nonneg D) _
  have hW : D.walk ^ (2 * r) = Aop D ^ (2 * r) + F := by
    rw [Aop_pow D (2 * r) (by omega)]; abel
  have hSFS : S * F * S = S * F := by
    rw [mul_assoc, ← Pi_mul_F, ← mul_assoc, Pi_mul_Pi]
  have hE : D.verifyEffect p r = X + S * F := by
    unfold FiniteScheme.verifyEffect
    rw [hW, Matrix.mul_add, Matrix.add_mul, hSFS]
  have haw : D.acceptedWeight p ρ = (((S * F) * ρ).trace).re := rfl
  have hacc : D.acceptance p r ρ = ((X * ρ).trace).re + D.acceptedWeight p ρ := by
    unfold FiniteScheme.acceptance born
    rw [hE, Matrix.add_mul, Matrix.trace_add, Complex.add_re, haw]
  have hT0 : 0 ≤ ((X * ρ).trace).re := trace_mul_nonneg (Pi_conj_psd D p (Apow_psd D r)) hρ
  have hY := trace_mul_nonneg (Pi_conj_psd D p (main_bound D r hr)) hρ
  have hYeq : S * ((c : ℂ) • Pop D - Aop D ^ (2 * r)) * S = (c : ℂ) • (S - S * F) - X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Pop, Matrix.mul_sub,
      Matrix.sub_mul, Pi_mul_G, Pi_mul_Pi, hSFS]
  rw [hYeq, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul,
    Matrix.sub_mul, Matrix.trace_sub, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re] at hY
  have hSρ : ((S * ρ).trace).re ≤ 1 := by
    have := trace_mul_nonneg (one_sub_Pi_psd D p) hρ
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, htrace] at this
    simp only [Complex.one_re] at this
    linarith
  rw [gap_eq, ← hcdef, hacc, ← haw] at *
  constructor
  · linarith
  · nlinarith
end LA3
end InvariantMoneySecurity.Decomposition
open InvariantMoneySecurity.Decomposition
theorem InvariantMoneySecurity.Decomposition.acceptance_vs_accepted_weight {n : ℕ} (D : FiniteScheme n)
    (p : Bits D.serialBits) (r : ℕ) (hr : 1 ≤ r)
    (ρ : Matrix (Bits n) (Bits n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    D.acceptedWeight p ρ ≤ D.acceptance p r ρ ∧
    D.acceptance p r ρ ≤ D.acceptedWeight p ρ +
      (1 - D.acceptedWeight p ρ) * (1 - D.gap) ^ (2 * r) :=
  LA3.lemma34 D p r hr ρ hρ htrace
set_option autoImplicit false
open scoped ComplexOrder
namespace InvariantMoneySecurity.Decomposition.MF65
open InvariantMoneySecurity.Decomposition
theorem appendBits_eq_iff {a b : ℕ} (X : Bits (a + b)) (u : Bits a) (v : Bits b) :
    X = appendBits u v ↔
      (fun j => X (Fin.castAdd b j)) = u ∧ (fun j => X (Fin.natAdd a j)) = v := by
  constructor
  · rintro rfl
    exact ⟨funext fun j => by simp [appendBits], funext fun j => by simp [appendBits]⟩
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [appendBits, ← h1]
    · simp [appendBits, ← h2]
theorem cqi_basis {a b : ℕ} (p : Bits a) (x : Bits b) :
    classicalQuantumInput p (ketbra (basisVector x)) = ketbra (basisVector (appendBits p x)) := by
  funext X Y
  simp only [classicalQuantumInput, ketbra, basisVector, appendBits_eq_iff]
  by_cases hX : (fun j => X (Fin.castAdd b j)) = p <;>
    by_cases hY : (fun j => Y (Fin.castAdd b j)) = p <;> simp [hX, hY]
theorem ketbra_basis_density {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    (ketbra (basisVector a)).PosSemidef ∧ (ketbra (basisVector a)).trace = 1 := by
  constructor
  · have h := Matrix.posSemidef_vecMulVec_self_star (basisVector a)
    convert h using 1
    funext x y
    simp [ketbra, Matrix.vecMulVec_apply, Pi.star_apply]
  · simp [Matrix.trace, ketbra, basisVector]
theorem card_object_pos {n : ℕ} (D : FiniteScheme n) : (0 : ℝ) < (D.ground.card : ℝ) := by
  exact_mod_cast D.ground_nonempty.card_pos
theorem card_object {n : ℕ} (D : FiniteScheme n) :
    (Finset.univ : Finset D.Object).card = D.ground.card := by
  simp [FiniteScheme.Object]
theorem mintAverage_mono {n : ℕ} (D : FiniteScheme n) (f g : Bits D.serialBits → D.Object → ℝ)
    (h : ∀ x : D.Object, f (D.invariant x) x ≤ g (D.invariant x) x) :
    D.mintAverage f ≤ D.mintAverage g := by
  unfold FiniteScheme.mintAverage
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.2 (card_object_pos D).le)
theorem mintAverage_affine {n : ℕ} (D : FiniteScheme n) (f : Bits D.serialBits → D.Object → ℝ)
    (c : ℝ) :
    D.mintAverage (fun p x => f p x + (1 - f p x) * c) =
      D.mintAverage f + (1 - D.mintAverage f) * c := by
  unfold FiniteScheme.mintAverage
  have hN := (card_object_pos D).ne'
  have hsum : ∑ x : D.Object, (f (D.invariant x) x + (1 - f (D.invariant x) x) * c) =
      (∑ x : D.Object, f (D.invariant x) x) * (1 - c) + (D.ground.card : ℝ) * c := by
    have : ∀ x : D.Object, f (D.invariant x) x + (1 - f (D.invariant x) x) * c =
        f (D.invariant x) x * (1 - c) + c := fun x => by ring
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, card_object,
      nsmul_eq_mul]
  rw [hsum]
  field_simp
  ring
theorem mintAverage_sq_le {n : ℕ} (D : FiniteScheme n) (f : Bits D.serialBits → D.Object → ℝ) :
    (D.mintAverage f) ^ 2 ≤ D.mintAverage (fun p x => f p x ^ 2) := by
  unfold FiniteScheme.mintAverage
  have hN := card_object_pos D
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset D.Object))
    (f := fun x => f (D.invariant x) x)
  rw [card_object] at hcs
  rw [mul_pow, inv_pow]
  calc ((D.ground.card : ℝ) ^ 2)⁻¹ * (∑ x : D.Object, f (D.invariant x) x) ^ 2
      ≤ ((D.ground.card : ℝ) ^ 2)⁻¹ * ((D.ground.card : ℝ) * ∑ x : D.Object, f (D.invariant x) x ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (D.ground.card : ℝ)⁻¹ * ∑ x : D.Object, f (D.invariant x) x ^ 2 := by
        field_simp
theorem posPoly_mul {q q' : Polynomial ℝ} (hq : PositivePolynomial q) (hq' : PositivePolynomial q') :
    PositivePolynomial (q * q') := fun n => by
  rw [Polynomial.eval_mul]; exact mul_pos (hq n) (hq' n)
theorem posPoly_const_mul {q : Polynomial ℝ} (hq : PositivePolynomial q) (c : ℝ) (hc : 0 < c) :
    PositivePolynomial (Polynomial.C c * q) := fun n => by
  rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_pos hc (hq n)
theorem not_negligible_iff (μ : ℕ → ℝ) :
    ¬ Negligible μ ↔ ∃ q : Polynomial ℝ, PositivePolynomial q ∧
      ∀ N : ℕ, ∃ n ≥ N, 1 / q.eval (n : ℝ) ≤ μ n := by
  unfold Negligible
  constructor
  · intro h
    by_contra h'
    apply h
    intro q hq
    by_contra h''
    apply h'
    refine ⟨q, hq, fun N => ?_⟩
    by_contra h3
    apply h''
    exact ⟨N, fun n hn => by
      by_contra h4
      exact h3 ⟨n, hn, not_lt.1 h4⟩⟩
  · rintro ⟨q, hq, h⟩ h'
    obtain ⟨N, hN⟩ := h' q hq
    obtain ⟨n, hn, hle⟩ := h N
    exact absurd (hN n hn) (not_lt.2 hle)
theorem poly_mul_exp_tendsto (q : Polynomial ℝ) :
    Filter.Tendsto (fun x : ℝ => q.eval x * Real.exp (-x)) Filter.atTop (nhds 0) := by
  have h : ∀ x : ℝ, q.eval x * Real.exp (-x) =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (x ^ k * Real.exp (-x)) := by
    intro x
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp only [h]
  have : (0 : ℝ) = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * 0 := by simp
  rw [this]
  refine tendsto_finsetSum _ fun k _ => ?_
  exact (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul _
theorem exp_neg_eventually_lt (q : Polynomial ℝ) (hq : PositivePolynomial q) :
    ∃ N : ℕ, ∀ n ≥ N, Real.exp (-(n : ℝ)) < 1 / q.eval (n : ℝ) := by
  have ht := (poly_mul_exp_tendsto q).comp tendsto_natCast_atTop_atTop
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [Function.comp] at h1
  rw [lt_div_iff₀ (hq n)]
  linarith [mul_comm (q.eval (n : ℝ)) (Real.exp (-(n : ℝ)))]
theorem gap_le_one {n : ℕ} (D : FiniteScheme n) : D.gap ≤ 1 := by
  unfold FiniteScheme.gap
  by_cases hb : BddAbove (insert (0 : ℝ) D.nonfixedEigenvalues)
  · have : (0 : ℝ) ≤ sSup (insert 0 D.nonfixedEigenvalues) :=
      le_csSup hb (Set.mem_insert _ _)
    linarith
  · rw [Real.sSup_def, dif_neg (by tauto)]
    norm_num
theorem mixing_error (D : Scheme) (hRM : D.RapidMixing) :
    ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (1 - (D.data n).gap) ^ (2 * D.rounds n) ∧
      (1 - (D.data n).gap) ^ (2 * D.rounds n) ≤ 1 ∧
      (1 - (D.data n).gap) ^ (2 * D.rounds n) ≤ Real.exp (-(n : ℝ)) := by
  obtain ⟨N, hN⟩ := hRM
  refine ⟨N + 1, fun n hn => ?_⟩
  have h1 := hN n (by omega)
  have hr : (1 : ℝ) ≤ D.rounds n := by exact_mod_cast D.rounds_pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hgap_pos : 0 < (D.data n).gap := by
    by_contra h
    push Not at h
    nlinarith
  have hgap1 := gap_le_one (D.data n)
  set g := (D.data n).gap
  set r := D.rounds n
  have hb0 : 0 ≤ 1 - g := by linarith
  have hb1 : 1 - g ≤ 1 := by linarith
  refine ⟨pow_nonneg hb0 _, pow_le_one₀ hb0 hb1, ?_⟩
  have hexp : 1 - g ≤ Real.exp (-g) := by
    have := Real.add_one_le_exp (-g); linarith
  calc (1 - g) ^ (2 * r) ≤ Real.exp (-g) ^ (2 * r) := pow_le_pow_left₀ hb0 hexp _
    _ = Real.exp (-(g * (2 * r : ℕ))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    _ ≤ Real.exp (-(n : ℝ)) := by
        apply Real.exp_le_exp.2
        push_cast
        nlinarith
theorem density_run {i o : ℕ → ℕ} (B : QPT i o) (n : ℕ) (a : Bits (i n)) :
    (B.run n (ketbra (basisVector a))).PosSemidef ∧ (B.run n (ketbra (basisVector a))).trace = 1 :=
  Infra.circuit_run_density (B.circuit n) _ (ketbra_basis_density a).1 (ketbra_basis_density a).2
theorem double_bound (D : Scheme) (B : D.Preparer) (A : D.Forger)
    (hA : ∀ n (a : Bits ((D.data n).serialBits + n)),
      A.run n (ketbra (basisVector a)) =
        kronSplit (B.run n (ketbra (basisVector a))) (B.run n (ketbra (basisVector a))))
    (n : ℕ) (hpos : 0 ≤ D.preparationAdvantage B n) :
    D.preparationAdvantage B n ^ 2 ≤ D.winMeasured A n := by
  set σ : Bits (D.data n).serialBits → (D.data n).Object → Matrix (Bits n) (Bits n) ℂ :=
    fun p x => B.run n (ketbra (basisVector (appendBits p x.val))) with hσ
  have hwin : D.winMeasured A n = (D.data n).mintAverage
      (fun p x => ((D.data n).acceptance p (D.rounds n) (σ p x)) ^ 2) := by
    unfold Scheme.winMeasured
    congr 1; funext p x
    rw [cqi_basis, hA, sq]
    have hd := density_run B n (appendBits p x.val)
    exact ((Infra.joint_acceptance_facts (D.data n) p (D.rounds n)).2 _ _ hd.1.1 hd.1.1)
  have hacc : D.preparationAdvantage B n ≤ (D.data n).mintAverage
      (fun p x => (D.data n).acceptance p (D.rounds n) (σ p x)) := by
    unfold Scheme.preparationAdvantage
    apply mintAverage_mono
    intro x
    have hd := density_run B n (appendBits ((D.data n).invariant x) x.val)
    exact (acceptance_vs_accepted_weight (D.data n) _ (D.rounds n) (D.rounds_pos n) _
      hd.1 hd.2).1
  rw [hwin]
  calc D.preparationAdvantage B n ^ 2
      ≤ ((D.data n).mintAverage
          (fun p x => (D.data n).acceptance p (D.rounds n) (σ p x))) ^ 2 :=
        pow_le_pow_left₀ hpos hacc 2
    _ ≤ _ := mintAverage_sq_le _ _
theorem marginal_bound (D : Scheme) (A : D.Forger) (B : D.Preparer)
    (hB : ∀ n (ρ : Matrix (Bits ((D.data n).serialBits + n)) (Bits ((D.data n).serialBits + n)) ℂ),
      B.run n ρ = firstMarginal (A.run n ρ)) (n : ℕ) :
    D.winMeasured A n ≤ D.preparationAdvantage B n +
      (1 - D.preparationAdvantage B n) * (1 - (D.data n).gap) ^ (2 * D.rounds n) := by
  unfold Scheme.preparationAdvantage
  rw [← mintAverage_affine]
  unfold Scheme.winMeasured
  apply mintAverage_mono
  intro x
  set p := (D.data n).invariant x
  rw [cqi_basis]
  have hdA := density_run A n (appendBits p x.val)
  have hdB := density_run B n (appendBits p x.val)
  have h1 := ((Infra.joint_acceptance_facts (D.data n) p (D.rounds n)).1 _ hdA.1).2
  rw [← hB] at h1
  have h2 := (acceptance_vs_accepted_weight (D.data n) p (D.rounds n) (D.rounds_pos n) _
      hdB.1 hdB.2).2
  exact h1.trans h2
end InvariantMoneySecurity.Decomposition.MF65
open InvariantMoneySecurity.Decomposition InvariantMoneySecurity.Decomposition.MF65 in
theorem InvariantMoneySecurity.Decomposition.measure_first_equivalence (D : Scheme) :
    (¬ D.Preparation → D.MeasureFirstFailure) ∧
    (D.RapidMixing → (D.MeasureFirstFailure ↔ ¬ D.Preparation)) := by
  have hdir1 : ¬ D.Preparation → D.MeasureFirstFailure := by
    intro hP
    unfold Scheme.Preparation at hP
    push Not at hP
    obtain ⟨B, hB⟩ := hP
    obtain ⟨q, hq, hio⟩ := (not_negligible_iff _).1 hB
    obtain ⟨A, hA⟩ := Infra.qpt_double B
    refine ⟨A, (not_negligible_iff _).2 ⟨q * q, posPoly_mul hq hq, fun N => ?_⟩⟩
    obtain ⟨n, hn, hle⟩ := hio N
    have hqn := hq n
    have hpos : 0 ≤ D.preparationAdvantage B n := le_trans (by positivity) hle
    refine ⟨n, hn, ?_⟩
    have h2 := double_bound D B A hA n hpos
    rw [Polynomial.eval_mul]
    calc 1 / (q.eval (n : ℝ) * q.eval (n : ℝ)) = (1 / q.eval (n : ℝ)) ^ 2 := by ring
      _ ≤ D.preparationAdvantage B n ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ ≤ _ := h2
  refine ⟨hdir1, fun hRM => ⟨fun hMF hP => ?_, hdir1⟩⟩
  obtain ⟨A, hA⟩ := hMF
  obtain ⟨B, hB⟩ := Infra.qpt_marginal (o := fun n => n) A
  apply hA
  intro q hq
  have h2q := posPoly_const_mul hq 2 (by norm_num)
  obtain ⟨N1, hN1⟩ := hP B _ h2q
  obtain ⟨N2, hN2⟩ := exp_neg_eventually_lt _ h2q
  obtain ⟨N3, hN3⟩ := mixing_error D hRM
  refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
  have hqn := hq n
  have e1 := hN1 n (le_of_max_le_left hn)
  have e2 := hN2 n (le_of_max_le_left (le_of_max_le_right hn))
  obtain ⟨c0, c1, c2⟩ := hN3 n (le_of_max_le_right (le_of_max_le_right hn))
  have hm := marginal_bound D A B hB n
  set a := D.preparationAdvantage B n
  set c := (1 - (D.data n).gap) ^ (2 * D.rounds n)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at e1 e2
  have hhalf : 1 / (2 * q.eval (n : ℝ)) = (1 / q.eval (n : ℝ)) / 2 := by
    field_simp
  rw [hhalf] at e1 e2
  have hac : a * (1 - c) < (1 / q.eval (n : ℝ)) / 2 := by
    rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · have : 0 < (1 / q.eval (n : ℝ)) / 2 := by positivity
      nlinarith
  have : D.winMeasured A n ≤ a * (1 - c) + c := by nlinarith
  linarith
set_option autoImplicit false
open scoped ComplexOrder
namespace InvariantMoneySecurity.Decomposition.MF67
open InvariantMoneySecurity.Decomposition
theorem appendBits_eq_iff {a b : ℕ} (X : Bits (a + b)) (u : Bits a) (v : Bits b) :
    X = appendBits u v ↔
      (fun j => X (Fin.castAdd b j)) = u ∧ (fun j => X (Fin.natAdd a j)) = v := by
  constructor
  · rintro rfl
    exact ⟨funext fun j => by simp [appendBits], funext fun j => by simp [appendBits]⟩
  · rintro ⟨h1, h2⟩
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp [appendBits, ← h1]
    · simp [appendBits, ← h2]
theorem cqi_basis {a b : ℕ} (p : Bits a) (x : Bits b) :
    classicalQuantumInput p (ketbra (basisVector x)) = ketbra (basisVector (appendBits p x)) := by
  funext X Y
  simp only [classicalQuantumInput, ketbra, basisVector, appendBits_eq_iff]
  by_cases hX : (fun j => X (Fin.castAdd b j)) = p <;>
    by_cases hY : (fun j => Y (Fin.castAdd b j)) = p <;> simp [hX, hY]
theorem ketbra_basis_density {α : Type} [Fintype α] [DecidableEq α] (a : α) :
    (ketbra (basisVector a)).PosSemidef ∧ (ketbra (basisVector a)).trace = 1 := by
  constructor
  · have h := Matrix.posSemidef_vecMulVec_self_star (basisVector a)
    convert h using 1
    funext x y
    simp [ketbra, Matrix.vecMulVec_apply, Pi.star_apply]
  · simp [Matrix.trace, ketbra, basisVector]
theorem card_object_pos {n : ℕ} (D : FiniteScheme n) : (0 : ℝ) < (D.ground.card : ℝ) := by
  exact_mod_cast D.ground_nonempty.card_pos
theorem run_sum {i o : ℕ} (C : Circuit i o) {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (ρ : ι → Matrix (Bits i) (Bits i) ℂ) :
    C.run (∑ y ∈ s, c y • ρ y) = ∑ y ∈ s, c y • C.run (ρ y) := by
  have hσ : C.operator * (C.initializer * (∑ y ∈ s, c y • ρ y) * C.initializer.conjTranspose) *
      C.operator.conjTranspose = ∑ y ∈ s, c y • (C.operator * (C.initializer * ρ y *
        C.initializer.conjTranspose) * C.operator.conjTranspose) := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hl : ∀ (P : Prop) [Decidable P] (f : ι → ℂ),
      (if P then ∑ j ∈ s, c j * f j else 0) = ∑ j ∈ s, c j * (if P then f j else 0) := by
    intro P _ f; split_ifs <;> simp
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  simp only [Circuit.run]
  simp only [hσ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hl, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_comm
theorem born_sum {α : Type} [Fintype α] (E : Matrix α α ℂ) {ι : Type} (s : Finset ι)
    (c : ι → ℝ) (ρ : ι → Matrix α α ℂ) :
    born E (∑ y ∈ s, ((c y : ℝ) : ℂ) • ρ y) = ∑ y ∈ s, c y * born E (ρ y) := by
  unfold born
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
theorem joint_sum {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (r : ℕ) {ι : Type}
    (s : Finset ι) (c : ι → ℝ) (ρ : ι → Matrix (Bits (n + n)) (Bits (n + n)) ℂ) :
    D.jointAcceptance p r (∑ y ∈ s, ((c y : ℝ) : ℂ) • ρ y) =
      ∑ y ∈ s, c y * D.jointAcceptance p r (ρ y) := by
  unfold FiniteScheme.jointAcceptance
  exact born_sum _ s c ρ
theorem dephase_cqi {a b : ℕ} (p : Bits a) (v : Bits b → ℂ) :
    dephase (classicalQuantumInput p (ketbra v)) =
      ∑ y : Bits b, (((‖v y‖ ^ 2 : ℝ)) : ℂ) • classicalQuantumInput p (ketbra (basisVector y)) := by
  funext X Y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dephase, classicalQuantumInput,
    ketbra, basisVector]
  by_cases hXY : X = Y
  · subst hXY
    by_cases hp : (fun j => X (Fin.castAdd b j)) = p
    · simp only [hp, and_self, if_true]
      rw [Finset.sum_eq_single (fun j => X (Fin.natAdd a j))]
      · simp only [if_true, star_one, mul_one]
        rw [show star (v fun j => X (Fin.natAdd a j)) =
          (starRingEnd ℂ) (v fun j => X (Fin.natAdd a j)) from rfl, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    · simp [hp]
  · simp only [hXY, if_false]
    symm
    apply Finset.sum_eq_zero
    intro y _
    by_cases hp : (fun j => X (Fin.castAdd b j)) = p ∧ (fun j => Y (Fin.castAdd b j)) = p
    · rw [if_pos hp]
      by_cases h1 : (fun j => X (Fin.natAdd a j)) = y
      · by_cases h2 : (fun j => Y (Fin.natAdd a j)) = y
        · exfalso; apply hXY
          rw [(appendBits_eq_iff X p y).2 ⟨hp.1, h1⟩, (appendBits_eq_iff Y p y).2 ⟨hp.2, h2⟩]
        · simp [h2]
      · simp [h1]
    · rw [if_neg hp]; simp
theorem norm_banknote_sq {n : ℕ} (D : FiniteScheme n) (p : Bits D.serialBits) (y : Bits n) :
    ‖D.banknote p y‖ ^ 2 = if y ∈ D.level p then ((D.level p).card : ℝ)⁻¹ else 0 := by
  unfold FiniteScheme.banknote uniformVector
  split_ifs with h
  · have hc : (0 : ℝ) < (D.level p).card := by exact_mod_cast Finset.card_pos.2 ⟨y, h⟩
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hc.le]
  · simp
theorem mint_regroup {n : ℕ} (D : FiniteScheme n) (g : Bits D.serialBits → Bits n → ℝ) :
    D.mintAverage (fun p _ => ∑ y : Bits n,
        (if y ∈ D.level p then ((D.level p).card : ℝ)⁻¹ else 0) * g p y) =
      D.mintAverage (fun p x => g p x.val) := by
  unfold FiniteScheme.mintAverage
  congr 1
  classical
  have hlevel : ∀ p, D.level p =
      (Finset.univ.filter (fun z : D.Object => D.invariant z = p)).map
        (Function.Embedding.subtype _) := by
    intro p
    ext y
    simp only [FiniteScheme.level, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨hy, h, hI⟩; exact ⟨⟨y, hy⟩, hI, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, z.2, hz⟩
  have hinner : ∀ p, ∑ y : Bits n,
      (if y ∈ D.level p then ((D.level p).card : ℝ)⁻¹ else 0) * g p y =
      ∑ z : D.Object, (if D.invariant z = p then
        ((Finset.univ.filter (fun z' : D.Object => D.invariant z' = p)).card : ℝ)⁻¹ else 0) *
          g p z.val := by
    intro p
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hlevel p, Finset.sum_map, Finset.card_map,
      ← Finset.sum_filter]
    rfl
  simp only [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hfib : ∀ x : D.Object, (if D.invariant z = D.invariant x then
      ((Finset.univ.filter (fun z' : D.Object => D.invariant z' = D.invariant x)).card : ℝ)⁻¹
        else 0) * g (D.invariant x) z.val =
      (if D.invariant x = D.invariant z then
      ((Finset.univ.filter (fun z' : D.Object => D.invariant z' = D.invariant z)).card : ℝ)⁻¹ *
        g (D.invariant z) z.val else 0) := by
    intro x
    by_cases h : D.invariant x = D.invariant z
    · rw [if_pos h.symm, if_pos h, h]
    · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
  simp only [hfib]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (0 : ℝ) < (Finset.univ.filter (fun z' : D.Object => D.invariant z' = D.invariant z)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨z, by simp⟩
  field_simp
theorem win_measure_eq (D : Scheme) (A A' : D.Forger)
    (hA' : ∀ n ρ, A'.run n ρ = A.run n (dephase ρ)) (n : ℕ) :
    D.win A' n = D.winMeasured A n := by
  unfold Scheme.win Scheme.winMeasured
  have : ∀ p : Bits (D.data n).serialBits,
      (D.data n).jointAcceptance p (D.rounds n)
        (A'.run n (classicalQuantumInput p (ketbra ((D.data n).banknote p)))) =
      ∑ y : Bits n, (if y ∈ (D.data n).level p then (((D.data n).level p).card : ℝ)⁻¹ else 0) *
        (D.data n).jointAcceptance p (D.rounds n)
          (A.run n (classicalQuantumInput p (ketbra (basisVector y)))) := by
    intro p
    rw [hA', dephase_cqi]
    unfold QPT.run
    rw [run_sum, joint_sum]
    simp only [norm_banknote_sq]
  simp only [this]
  exact mint_regroup (D.data n) (fun p y => (D.data n).jointAcceptance p (D.rounds n)
    (A.run n (classicalQuantumInput p (ketbra (basisVector y)))))
theorem winMeasured_nonneg (D : Scheme) (A : D.Forger) (n : ℕ) : 0 ≤ D.winMeasured A n := by
  unfold Scheme.winMeasured FiniteScheme.mintAverage
  apply mul_nonneg (inv_nonneg.2 (card_object_pos _).le)
  apply Finset.sum_nonneg
  intro x _
  dsimp only
  rw [cqi_basis]
  have hd := Infra.circuit_run_density (A.circuit n) _
    (ketbra_basis_density (appendBits ((D.data n).invariant x) x.val)).1
    (ketbra_basis_density (appendBits ((D.data n).invariant x) x.val)).2
  exact ((Infra.joint_acceptance_facts (D.data n) _ (D.rounds n)).1 _ hd.1).1
theorem posPoly_mul {q q' : Polynomial ℝ} (hq : PositivePolynomial q) (hq' : PositivePolynomial q') :
    PositivePolynomial (q * q') := fun n => by
  rw [Polynomial.eval_mul]; exact mul_pos (hq n) (hq' n)
end InvariantMoneySecurity.Decomposition.MF67
open InvariantMoneySecurity.Decomposition InvariantMoneySecurity.Decomposition.MF67 in
theorem solution (D : Scheme) :
    (¬ D.Preparation → ¬ D.Secure) ∧
    (D.RapidMixing → (¬ D.Secure ↔ (¬ D.Preparation ∨ ¬ D.Transfer))) := by
  have hmeas : ∀ A : D.Forger, ∃ A' : D.Forger, D.win A' = D.winMeasured A := by
    intro A
    obtain ⟨A', hA'⟩ := Infra.qpt_measure A
    exact ⟨A', funext (win_measure_eq D A A' hA')⟩
  have h1 : ¬ D.Preparation → ¬ D.Secure := by
    intro hP hS
    obtain ⟨A, hA⟩ := (measure_first_equivalence D).1 hP
    obtain ⟨A', hA'⟩ := hmeas A
    apply hA
    rw [← hA']
    exact hS A'
  refine ⟨h1, fun hRM => ⟨fun hS => ?_, ?_⟩⟩
  · by_contra h
    push Not at h
    obtain ⟨hP, q, hq, hT⟩ := h
    apply hS
    intro A
    obtain ⟨B, ν, hν0, hνneg, hineq⟩ := hT A
    have hBneg : Negligible (D.winMeasured B) := by
      by_contra hB
      exact ((measure_first_equivalence D).2 hRM).1 ⟨B, hB⟩ hP
    intro q' hq'
    have h2 : PositivePolynomial (Polynomial.C 2 * (q * q')) := fun n => by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_pos (by norm_num) (posPoly_mul hq hq' n)
    have h3 : PositivePolynomial (Polynomial.C 2 * q') := fun n => by
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      exact mul_pos (by norm_num) (hq' n)
    obtain ⟨N1, hN1⟩ := hBneg _ h2
    obtain ⟨N2, hN2⟩ := hνneg _ h3
    refine ⟨max 1 (max N1 N2), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_of_max_le_left hn
    have e1 := hN1 n (le_of_max_le_left (le_of_max_le_right hn))
    have e2 := hN2 n (le_of_max_le_right (le_of_max_le_right hn))
    have hi := hineq n hn1
    simp only [Polynomial.eval_mul, Polynomial.eval_C] at e1 e2
    have hqn := hq n
    have hq'n := hq' n
    set a := q.eval (n : ℝ)
    set b := q'.eval (n : ℝ)
    have k1 : a * D.winMeasured B n < 1 / (2 * b) := by
      have : a * D.winMeasured B n < a * (1 / (2 * (a * b))) := mul_lt_mul_of_pos_left e1 hqn
      calc a * D.winMeasured B n < a * (1 / (2 * (a * b))) := this
        _ = 1 / (2 * b) := by field_simp
    have k2 : 1 / (2 * b) + 1 / (2 * b) = 1 / b := by field_simp; ring
    linarith
  · rintro (hP | hT)
    · exact h1 hP
    · intro hS
      apply hT
      refine ⟨1, fun n => by simp, fun A => ⟨A, fun n => max (D.win A n) 0,
        fun n => le_max_right _ _, ?_, fun n _ => ?_⟩⟩
      · intro q hq
        obtain ⟨N, hN⟩ := hS A q hq
        exact ⟨N, fun n hn => max_lt (hN n hn) (by have := hq n; positivity)⟩
      · have := winMeasured_nonneg D A n
        simp only [Polynomial.eval_one, one_mul]
        linarith [le_max_left (D.win A n) 0]
