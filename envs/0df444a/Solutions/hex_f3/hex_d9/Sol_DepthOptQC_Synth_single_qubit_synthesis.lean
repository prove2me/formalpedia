-- Prove2me | solution 1 for DepthOptQC.Synth.single_qubit_synthesis
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:27:09.625956+00:00
-- url     : https://prove2.me/submissions/f3bfd33c-f58f-4d7f-a951-95868019bad3

import Theorems.hex_0f.hex_c3.Thm_DepthOptQC_Synth_lemma_6
import Theorems.hex_58.hex_7e.Thm_DepthOptQC_Synth_gqnc_to_htcx
import Theorems.hex_96.hex_a7.Thm_DepthOptQC_Synth_gqacf_to_wide
import Definitions.hex_70.hex_69.Def_DepthOptQC_Synth_gqacfGateSet
import Definitions.hex_9e.hex_06.Def_DepthOptQC_Synth_CleanlyComputes
import Definitions.hex_51.hex_10.Def_DepthOptQC_Synth_thresh
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_02.hex_60.Def_DepthOptQC_Synth_LayeredCircuit
import Definitions.hex_56.hex_d8.Def_DepthOptQC_Synth_gqncGateSet
import Definitions.hex_b1.hex_e0.Def_DepthOptQC_Synth_CleanlyApprox
import Definitions.hex_3f.hex_39.Def_DepthOptQC_Synth_rzQ
import Definitions.hex_e5.hex_75.Def_DepthOptQC_Synth_precLog
import Theorems.hex_04.hex_5e.Thm_DepthOptQC_Synth_lemma_5
import Theorems.hex_2f.hex_2a.Thm_DepthOptQC_Synth_lemma_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open DepthOptQC.Synth
open QAlgorithms

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
namespace L3

/-! ## Classical (permutation) semantics -/

/-- the permutation matrix of a function on basis states -/
noncomputable def permMat {n : ℕ} (F : Qubits n → Qubits n) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => if y = F z then 1 else 0

lemma permMat_mul {n : ℕ} (F G : Qubits n → Qubits n) :
    permMat F * permMat G = permMat (F ∘ G) := by
  ext y z
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (G z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma permMat_id {n : ℕ} : permMat (id : Qubits n → Qubits n) = 1 := by
  ext y z
  simp [permMat, Matrix.one_apply]

lemma act_permMat_ket {n : ℕ} (F : Qubits n → Qubits n) (z : Qubits n) :
    act (permMat F) (ket z) = ket (F z) := by
  unfold act ket
  ext y
  simp only [permMat, Matrix.mulVec, dotProduct, Matrix.of_apply, EuclideanSpace.single_apply,
    PiLp.toLp_apply]
  rw [Finset.sum_eq_single z]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-! ## Reversible gates -/

/-- a reversible gate: NOT on `t`, CNOT `c → t`, or Toffoli `c₁ c₂ → t` -/
inductive RG (n : ℕ) where
  | x (t : Fin n)
  | cx (c t : Fin n)
  | ccx (c₁ c₂ t : Fin n)

namespace RG

variable {n : ℕ}

def targ : RG n → Fin n
  | x t => t
  | cx _ t => t
  | ccx _ _ t => t

/-- the control value -/
def ctrl : RG n → Qubits n → Bool
  | x _ => fun _ => true
  | cx c _ => fun z => z c
  | ccx c₁ c₂ _ => fun z => z c₁ && z c₂

/-- the wires of the gate -/
def wires : RG n → Set (Fin n)
  | x t => {t}
  | cx c t => {c, t}
  | ccx c₁ c₂ t => {c₁, c₂, t}

/-- the control wires -/
def cwires : RG n → Set (Fin n)
  | x _ => ∅
  | cx c _ => {c}
  | ccx c₁ c₂ _ => {c₁, c₂}

def Valid : RG n → Prop
  | x _ => True
  | cx c t => c ≠ t
  | ccx c₁ c₂ t => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t

/-- the classical action -/
def fn (g : RG n) (z : Qubits n) : Qubits n :=
  Function.update z g.targ (xor (z g.targ) (g.ctrl z))

lemma targ_mem (g : RG n) : g.targ ∈ g.wires := by
  cases g <;> simp [targ, wires]

lemma cwires_sub (g : RG n) : g.cwires ⊆ g.wires := by
  cases g <;> intro w hw <;>
    simp only [cwires, wires, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hw ⊢ <;>
    tauto

lemma targ_not_cwires (g : RG n) (hg : g.Valid) : g.targ ∉ g.cwires := by
  cases g with
  | x t => simp [cwires]
  | cx c t => simp only [targ, cwires, Set.mem_singleton_iff]; exact fun h => hg h.symm
  | ccx c₁ c₂ t =>
    simp only [targ, cwires, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => hg.2.1 h.symm, fun h => hg.2.2 h.symm⟩

/-- the control value depends only on the control wires -/
lemma ctrl_congr (g : RG n) (z z' : Qubits n) (h : ∀ w ∈ g.cwires, z w = z' w) :
    g.ctrl z = g.ctrl z' := by
  cases g with
  | x t => rfl
  | cx c t => exact h c (by simp [cwires])
  | ccx c₁ c₂ t =>
    simp only [ctrl]
    rw [h c₁ (by simp [cwires]), h c₂ (by simp [cwires])]

noncomputable def toffMat : Matrix (Qubits 3) (Qubits 3) ℂ :=
  Matrix.of fun y z => if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then 1 else 0

lemma mem_x : Gate.ofMatrix1 pauliX ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev]

lemma mem_cx : Gate.ofMatrix2 cnot ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev]

lemma mem_ccx : (⟨3, toffMat⟩ : Gate) ∈ QuantumLTF.Membership.gatesRev := by
  simp [QuantumLTF.Membership.gatesRev, toffMat]

def mkX (t : Fin n) : GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨Gate.ofMatrix1 pauliX, mem_x, ⟨![t], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

def mkCX (c t : Fin n) (h : c ≠ t) : GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨Gate.ofMatrix2 cnot, mem_cx, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

noncomputable def mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    GateApp QuantumLTF.Membership.gatesRev n :=
  ⟨⟨3, toffMat⟩, mem_ccx, ⟨![c₁, c₂, t], by
    intro a b hab
    obtain ⟨h1, h2, h3⟩ := h
    fin_cases a <;> fin_cases b <;> simp at hab <;>
      first | rfl | exact absurd hab h1 | exact absurd hab.symm h1 | exact absurd hab h2 |
        exact absurd hab.symm h2 | exact absurd hab h3 | exact absurd hab.symm h3⟩⟩

/-- the gate application (a NOT on the target for invalid data) -/
noncomputable def toApp : RG n → GateApp QuantumLTF.Membership.gatesRev n
  | x t => mkX t
  | cx c t => if h : c ≠ t then mkCX c t h else mkX t
  | ccx c₁ c₂ t => if h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then mkCCX c₁ c₂ t h else mkX t

lemma range_mkX (t : Fin n) : Set.range (mkX t).wires = {t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : ∀ b : Fin 1, (![t] : Fin 1 → Fin n) b = t := fun b => Matrix.cons_val_fin_one t ![] b
    exact Set.mem_singleton_iff.mpr (h1 a)
  · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩

lemma range_mkCX (c t : Fin n) (h : c ≠ t) : Set.range (mkCX c t h).wires = {c, t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    show (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n))
    have : ∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma range_mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    Set.range (mkCCX c₁ c₂ t h).wires = {c₁, c₂, t} := by
  ext w
  constructor
  · rintro ⟨a, rfl⟩
    show (![c₁, c₂, t] : Fin 3 → Fin n) a ∈ ({c₁, c₂, t} : Set (Fin n))
    have : ∀ a : Fin 3, (![c₁, c₂, t] : Fin 3 → Fin n) a ∈ ({c₁, c₂, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl | rfl)
    · exact ⟨(0 : Fin 3), rfl⟩
    · exact ⟨(1 : Fin 3), rfl⟩
    · exact ⟨(2 : Fin 3), rfl⟩

lemma toApp_cx (c t : Fin n) (h : c ≠ t) : toApp (cx c t) = mkCX c t h := dif_pos h

lemma toApp_ccx (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    toApp (ccx c₁ c₂ t) = mkCCX c₁ c₂ t h := dif_pos h

lemma range_toApp (g : RG n) (hg : g.Valid) : Set.range (toApp g).wires = g.wires := by
  cases g with
  | x t => exact range_mkX t
  | cx c t => rw [toApp_cx c t hg]; exact range_mkCX c t hg
  | ccx c₁ c₂ t => rw [toApp_ccx c₁ c₂ t hg]; exact range_mkCCX c₁ c₂ t hg

lemma embed_mkX (t : Fin n) : embedOp (mkX t).gate.mat (mkX t).wires = permMat (x t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkX t).wires → y a = z a then
      (if y t = z t then (0 : ℂ) else 1) else 0) =
    (if y = Function.update z t (xor (z t) true) then 1 else 0)
  simp only [range_mkX, Set.mem_singleton_iff, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = t → y a = z a
  · rw [if_pos h1]
    simp only [eq_true h1, and_true]
    cases hy : y t <;> cases hz : z t <;> simp
  · rw [if_neg h1]
    simp [h1]

lemma embed_mkCX (c t : Fin n) (h : c ≠ t) :
    embedOp (mkCX c t h).gate.mat (mkCX c t h).wires = permMat (cx c t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkCX c t h).wires → y a = z a then
      (if y c = z c ∧ y t = xor (z t) (z c) then (1 : ℂ) else 0) else 0) =
    (if y = Function.update z t (xor (z t) (z c)) then 1 else 0)
  simp only [range_mkCX, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = c ∧ ¬a = t → y a = z a
  · rw [if_pos h1]
    by_cases h2 : y c = z c
    · have h3 : ∀ a, ¬ a = t → y a = z a := by
        intro a ha
        by_cases hac : a = c
        · rw [hac]; exact h2
        · exact h1 a ⟨hac, ha⟩
      simp only [h2, true_and, eq_true h3, and_true]
    · have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h2 (h3 c h)
      simp [h2, this]
  · rw [if_neg h1]
    have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h1 (fun a ha => h3 a ha.2)
    simp [this]

lemma embed_mkCCX (c₁ c₂ t : Fin n) (h : c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t) :
    embedOp (mkCCX c₁ c₂ t h).gate.mat (mkCCX c₁ c₂ t h).wires = permMat (ccx c₁ c₂ t).fn := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mkCCX c₁ c₂ t h).wires → y a = z a then
      (if y c₁ = z c₁ ∧ y c₂ = z c₂ ∧ y t = xor (z t) (z c₁ && z c₂) then (1 : ℂ) else 0) else 0) =
    (if y = Function.update z t (xor (z t) (z c₁ && z c₂)) then 1 else 0)
  simp only [range_mkCCX, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Function.eq_update_iff]
  by_cases h1 : ∀ a, ¬a = c₁ ∧ ¬a = c₂ ∧ ¬a = t → y a = z a
  · rw [if_pos h1]
    by_cases h2 : y c₁ = z c₁ ∧ y c₂ = z c₂
    · have h3 : ∀ a, ¬ a = t → y a = z a := by
        intro a ha
        by_cases hac : a = c₁
        · rw [hac]; exact h2.1
        · by_cases hac2 : a = c₂
          · rw [hac2]; exact h2.2
          · exact h1 a ⟨hac, hac2, ha⟩
      simp only [h2.1, h2.2, true_and, eq_true h3, and_true]
    · have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h2 ⟨h3 c₁ h.2.1, h3 c₂ h.2.2⟩
      have h2' : ¬ (y c₁ = z c₁ ∧ y c₂ = z c₂ ∧ y t = xor (z t) (z c₁ && z c₂)) :=
        fun hh => h2 ⟨hh.1, hh.2.1⟩
      rw [if_neg h2']
      simp [this]
  · rw [if_neg h1]
    have : ¬ (∀ a, a ≠ t → y a = z a) := fun h3 => h1 (fun a ha => h3 a ha.2.2)
    simp [this]

lemma embed_toApp (g : RG n) (hg : g.Valid) :
    embedOp (toApp g).gate.mat (toApp g).wires = permMat g.fn := by
  cases g with
  | x t => exact embed_mkX t
  | cx c t => rw [toApp_cx c t hg]; exact embed_mkCX c t hg
  | ccx c₁ c₂ t => rw [toApp_ccx c₁ c₂ t hg]; exact embed_mkCCX c₁ c₂ t hg

end RG

open RG

lemma unitary_map {n : ℕ} (gs : List (RG n)) (hv : ∀ g ∈ gs, g.Valid) :
    Circuit.unitary (gs.map toApp) = permMat (fun z => gs.foldl (fun z g => g.fn z) z) := by
  unfold Circuit.unitary
  induction gs with
  | nil => exact permMat_id.symm
  | cons g gs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.map_map]
    have ih' := ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_map] at ih'
    rw [ih', embed_toApp g (hv g List.mem_cons_self), permMat_mul]
    rfl

/-! ## Layers of disjoint reversible gates -/

section layers

variable {n : ℕ}

lemma any_congr_mem {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

lemma pw_mem {α : Type} (R : α → α → Prop) (hsymm : ∀ a b, R a b → R b a) :
    ∀ (l : List α), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons c l ih =>
    intro hp a ha b hb hab
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hab
      · exact hp.1 b hb'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hsymm _ _ (hp.1 a ha')
      · exact ih hp.2 a ha' b hb' hab

def LayerOK (gs : List (RG n)) : Prop :=
  (∀ g ∈ gs, g.Valid) ∧ gs.Pairwise (fun g h => Disjoint g.wires h.wires)

open Classical in
noncomputable def mkLayer (gs : List (RG n)) : Layer QuantumLTF.Membership.gatesRev n :=
  if h : LayerOK gs then
    ⟨gs.map toApp, by
      rw [List.pairwise_map]
      refine h.2.imp_of_mem ?_
      intro a b ha hb hab
      rw [range_toApp a (h.1 a ha), range_toApp b (h.1 b hb)]
      exact hab⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayer_gates (gs : List (RG n)) (h : LayerOK gs) : (mkLayer gs).gates = gs.map toApp := by
  unfold mkLayer; rw [dif_pos h]

lemma mkLayer_len (gs : List (RG n)) : (mkLayer gs).gates.length ≤ gs.length := by
  unfold mkLayer
  split_ifs
  · simp
  · simp

noncomputable def mkLC (ls : List (List (RG n))) : LayeredCircuit QuantumLTF.Membership.gatesRev n :=
  ls.map mkLayer

lemma mkLC_depth (ls : List (List (RG n))) : (mkLC ls).depth = ls.length := by
  simp [mkLC, LayeredCircuit.depth]

lemma mkLC_size (ls : List (List (RG n))) : (mkLC ls).size ≤ (ls.map List.length).sum := by
  unfold mkLC LayeredCircuit.size
  rw [List.map_map]
  apply List.sum_le_sum
  intro gs _
  exact mkLayer_len gs

/-- the classical action of a list of layers -/
def evalL (ls : List (List (RG n))) (z : Qubits n) : Qubits n :=
  ls.foldl (fun z gs => gs.foldl (fun z g => g.fn z) z) z

lemma mkLC_unitary (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) :
    (mkLC ls).unitary = permMat (evalL ls) := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit mkLC
  have hflat : ((ls.map mkLayer).map Layer.gates).flatten = (ls.flatten).map toApp := by
    rw [List.map_map, List.map_flatten]
    congr 1
    apply List.map_congr_left
    intro gs hgs
    exact mkLayer_gates gs (h gs hgs)
  rw [hflat, unitary_map]
  · congr 1
    funext z
    unfold evalL
    rw [List.foldl_flatten]
  · intro g hg
    obtain ⟨gs, hgs, hg'⟩ := List.mem_flatten.mp hg
    exact (h gs hgs).1 g hg'

lemma evalL_append (l₁ l₂ : List (List (RG n))) (z : Qubits n) :
    evalL (l₁ ++ l₂) z = evalL l₂ (evalL l₁ z) := by
  unfold evalL; rw [List.foldl_append]

/-- one layer acts by independent xor-updates of its targets -/
lemma fold_layer (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) (w : Fin n) :
    gs.foldl (fun z g => g.fn z) z w = xor (z w) (gs.any (fun g => decide (g.targ = w) && g.ctrl z)) := by
  induction gs generalizing z with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hv, hp⟩ := h
    rw [List.pairwise_cons] at hp
    have h' : LayerOK gs := ⟨fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'), hp.2⟩
    rw [List.foldl_cons, ih h' (g.fn z)]
    have hctrl : ∀ g' ∈ gs, g'.ctrl (g.fn z) = g'.ctrl z := by
      intro g' hg'
      apply ctrl_congr
      intro w' hw'
      have hne : w' ≠ g.targ := by
        intro he
        have hd := hp.1 g' hg'
        exact Set.disjoint_left.mp hd (he ▸ targ_mem g) (cwires_sub g' hw')
      simp [fn, Function.update_of_ne hne]
    have hany : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl (g.fn z)) =
        (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) := by
      apply any_congr_mem
      intro g' hg'
      rw [hctrl g' hg']
    rw [hany, List.any_cons]
    by_cases hw : g.targ = w
    · have hnone : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) = false := by
        rw [List.any_eq_false]
        intro g' hg'
        have hd := hp.1 g' hg'
        have : g'.targ ≠ w := by
          intro he
          exact Set.disjoint_left.mp hd (hw ▸ targ_mem g) (he ▸ targ_mem g')
        simp [this]
      rw [hnone]
      subst hw
      simp [fn]
    · simp [fn, Function.update_of_ne (Ne.symm hw), hw]

/-- the controls of a layer are not changed by it -/
lemma layer_ctrl_fixed (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) (g : RG n) (hg : g ∈ gs) :
    g.ctrl (gs.foldl (fun z g => g.fn z) z) = g.ctrl z := by
  apply ctrl_congr
  intro w hw
  rw [fold_layer gs h]
  have : (gs.any fun g' => decide (g'.targ = w) && g'.ctrl z) = false := by
    rw [List.any_eq_false]
    intro g' hg'
    have : g'.targ ≠ w := by
      intro he
      by_cases hgg : g' = g
      · subst hgg
        exact targ_not_cwires g' (h.1 g' hg') (he ▸ hw)
      · obtain ⟨_, hp⟩ := h
        have hd : Disjoint g'.wires g.wires :=
          pw_mem _ (fun (a b : RG n) (hab : Disjoint a.wires b.wires) => hab.symm) gs hp g' hg' g hg hgg
        exact Set.disjoint_left.mp hd (targ_mem g') (he ▸ cwires_sub g hw)
    simp [this]
  rw [this, Bool.xor_false]

/-- a layer is an involution -/
lemma layer_invol (gs : List (RG n)) (h : LayerOK gs) (z : Qubits n) :
    gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z) = z := by
  funext w
  rw [fold_layer gs h, fold_layer gs h]
  have : (gs.any fun g => decide (g.targ = w) && g.ctrl (gs.foldl (fun z g => g.fn z) z)) =
      (gs.any fun g => decide (g.targ = w) && g.ctrl z) := by
    apply any_congr_mem
    intro g hg
    rw [layer_ctrl_fixed gs h z g hg]
  rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma evalL_reverse (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) (z : Qubits n) :
    evalL ls.reverse (evalL ls z) = z := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    rw [List.reverse_cons, evalL_append]
    have h1 : evalL (gs :: ls) z = evalL ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => h gs' (List.mem_cons_of_mem _ hgs'))]
    show (gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z)) = z
    exact layer_invol gs (h gs List.mem_cons_self) z

lemma fold_untouched (gs : List (RG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.wires) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) z w = z w := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]
    have hne : w ≠ g.targ := fun he => hw g List.mem_cons_self (he ▸ targ_mem g)
    simp [fn, Function.update_of_ne hne]

lemma fold_update (gs : List (RG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.wires) (v : Bool) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) (Function.update z w v) =
      Function.update (gs.foldl (fun z g => g.fn z) z) w v := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, List.foldl_cons]
    have hne : w ≠ g.targ := fun he => hw g List.mem_cons_self (he ▸ targ_mem g)
    have hc : g.ctrl (Function.update z w v) = g.ctrl z := by
      apply ctrl_congr
      intro w' hw'
      have : w' ≠ w := fun he => hw g List.mem_cons_self (he ▸ cwires_sub g hw')
      rw [Function.update_of_ne this]
    have : g.fn (Function.update z w v) = Function.update (g.fn z) w v := by
      unfold fn
      rw [hc, Function.update_of_ne (Ne.symm hne), Function.update_comm (Ne.symm hne)]
    rw [this, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]

/-- wires untouched by every gate keep their values -/
lemma evalL_untouched (ls : List (List (RG n))) (w : Fin n)
    (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.wires) : ∀ z : Qubits n, evalL ls z w = z w := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    have h1 : evalL (gs :: ls) z = evalL ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs'))]
    exact fold_untouched gs w (hw gs List.mem_cons_self) z

/-- updating an untouched wire commutes with the layers -/
lemma evalL_update (ls : List (List (RG n))) (w : Fin n)
    (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.wires) (v : Bool) :
    ∀ z : Qubits n, evalL ls (Function.update z w v) = Function.update (evalL ls z) w v := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    have h1 : ∀ z', evalL (gs :: ls) z' = evalL ls (gs.foldl (fun z g => g.fn z) z') := fun _ => rfl
    rw [h1, h1, fold_update gs w (hw gs List.mem_cons_self) v z,
      ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs'))]

end layers

end L3

namespace L3

/-! ## Block comparison arithmetic -/

def bv (b : Bool) : ℕ := if b then 1 else 0

lemma bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

/-- the value of the bits `j·2^r, …, (j+1)·2^r − 1` -/
def blk (bits : ℕ → Bool) (r j : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (2 ^ r), 2 ^ t * bv (bits (j * 2 ^ r + t))

lemma blk_zero (bits : ℕ → Bool) (j : ℕ) : blk bits 0 j = bv (bits j) := by
  simp [blk]

lemma blk_succ (bits : ℕ → Bool) (r j : ℕ) :
    blk bits (r + 1) j = blk bits r (2 * j) + 2 ^ (2 ^ r) * blk bits r (2 * j + 1) := by
  unfold blk
  rw [show 2 ^ (r + 1) = 2 ^ r + 2 ^ r by ring, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    congr 3
    ring
  · apply Finset.sum_congr rfl
    intro t _
    rw [pow_add]
    have : j * (2 ^ r + 2 ^ r) + (2 ^ r + t) = (2 * j + 1) * 2 ^ r + t := by ring
    rw [this]
    ring

lemma geom_lt (bits : ℕ → ℕ) (hb : ∀ t, bits t ≤ 1) (k : ℕ) :
    ∑ t ∈ Finset.range k, 2 ^ t * bits t < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have := hb k
    have h2 : 2 ^ k * bits k ≤ 2 ^ k := by nlinarith [Nat.two_pow_pos k]
    omega

lemma blk_lt (bits : ℕ → Bool) (r j : ℕ) : blk bits r j < 2 ^ (2 ^ r) :=
  geom_lt (fun t => bv (bits (j * 2 ^ r + t))) (fun t => bv_le _) _

lemma lex_lt (a a' b b' B : ℕ) (ha : a < B) (ha' : a' < B) :
    a + B * b < a' + B * b' ↔ b < b' ∨ (b = b' ∧ a < a') := by
  constructor
  · intro h
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact Or.inl hb
    · subst hb; right; exact ⟨rfl, by omega⟩
    · exfalso
      have : B * (b' + 1) ≤ B * b := Nat.mul_le_mul_left B hb
      nlinarith
  · rintro (hb | ⟨rfl, hab⟩)
    · have : B * (b + 1) ≤ B * b' := Nat.mul_le_mul_left B hb
      nlinarith
    · omega

lemma lex_eq (a a' b b' B : ℕ) (ha : a < B) (ha' : a' < B) :
    a + B * b = a' + B * b' ↔ b = b' ∧ a = a' := by
  constructor
  · intro h
    rcases lt_trichotomy b b' with hb | hb | hb
    · exfalso
      have : B * (b + 1) ≤ B * b' := Nat.mul_le_mul_left B hb
      nlinarith
    · subst hb; exact ⟨rfl, by omega⟩
    · exfalso
      have : B * (b' + 1) ≤ B * b := Nat.mul_le_mul_left B hb
      nlinarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- equality summary of a block -/
def EV (bx bm : ℕ → Bool) (r j : ℕ) : Bool := decide (blk bx r j = blk bm r j)

/-- less-than summary of a block -/
def LV (bx bm : ℕ → Bool) (r j : ℕ) : Bool := decide (blk bx r j < blk bm r j)

lemma EV_succ (bx bm : ℕ → Bool) (r j : ℕ) :
    EV bx bm (r + 1) j = (EV bx bm r (2 * j + 1) && EV bx bm r (2 * j)) := by
  unfold EV
  rw [blk_succ, blk_succ]
  simp only [lex_eq _ _ _ _ _ (blk_lt _ _ _) (blk_lt _ _ _), Bool.decide_and]

lemma LV_succ (bx bm : ℕ → Bool) (r j : ℕ) :
    LV bx bm (r + 1) j = xor (LV bx bm r (2 * j + 1)) (EV bx bm r (2 * j + 1) && LV bx bm r (2 * j)) := by
  unfold LV EV
  rw [blk_succ, blk_succ]
  simp only [lex_lt _ _ _ _ _ (blk_lt _ _ _) (blk_lt _ _ _)]
  by_cases h1 : blk bx r (2 * j + 1) < blk bm r (2 * j + 1)
  · have h2 : ¬ blk bx r (2 * j + 1) = blk bm r (2 * j + 1) := by omega
    simp [h1, h2]
  · by_cases h2 : blk bx r (2 * j + 1) = blk bm r (2 * j + 1)
    · simp [h1, h2]
    · simp [h1, h2]

lemma EV_zero (bx bm : ℕ → Bool) (j : ℕ) : EV bx bm 0 j = (bx j == bm j) := by
  unfold EV
  rw [blk_zero, blk_zero]
  cases bx j <;> cases bm j <;> simp [bv]

lemma LV_zero (bx bm : ℕ → Bool) (j : ℕ) : LV bx bm 0 j = (!bx j && bm j) := by
  unfold LV
  rw [blk_zero, blk_zero]
  cases bx j <;> cases bm j <;> simp [bv]

lemma blk_root (bits : ℕ → Bool) (l : ℕ) :
    blk bits l 0 = ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bits t) := by
  simp [blk]

lemma sum_testBit (M K : ℕ) (hM : M < 2 ^ K) :
    ∑ t ∈ Finset.range K, 2 ^ t * bv (M.testBit t) = M := by
  induction K generalizing M with
  | zero => simp at hM; subst hM; simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    have h2 : M / 2 < 2 ^ K := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hM; exact hM
    have : ∑ t ∈ Finset.range K, 2 ^ (t + 1) * bv (M.testBit (t + 1)) =
        2 * ∑ t ∈ Finset.range K, 2 ^ t * bv ((M / 2).testBit t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [this, ih (M / 2) h2]
    have h0 : bv (M.testBit 0) = M % 2 := by
      unfold bv
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one M with h | h <;> simp [h]
    simp only [pow_zero, one_mul, h0]
    omega

lemma sum_bits (m l : ℕ) (hml : m ≤ 2 ^ l) (x : Fin m → Bool) :
    ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) =
      intVal x := by
  unfold intVal
  rw [← Finset.sum_range_add_sum_Ico _ hml]
  have h0 : ∑ t ∈ Finset.Ico m (2 ^ l), 2 ^ t * bv (if h : t < m then x ⟨t, h⟩ else false) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    have : ¬ t < m := by simp at ht; omega
    simp [this, bv]
  rw [h0, add_zero, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.is_lt, dif_pos, Fin.eta, bv]
  split_ifs <;> simp

end L3

namespace L3

/-! ## Wires of the comparison tree -/

section wires

variable (m l : ℕ)

/-- tree nodes `(r, j)` with `r ≤ l` and `j < 2^(l-r)` -/
abbrev Node := {p : Fin (l + 1) × Fin (2 ^ l) // p.2.val < 2 ^ (l - p.1.val)}

/-- ancilla labels: `false` = equality bit, `true` = less-than bit -/
abbrev Anc := Bool × Node l

noncomputable def eA : Anc l ≃ Fin (Fintype.card (Anc l)) := Fintype.equivFin (Anc l)

abbrev NW := m + 1 + Fintype.card (Anc l)

def inW (j : Fin m) : Fin (NW m l) := Fin.castAdd _ (Fin.castAdd 1 j)

def outW : Fin (NW m l) := Fin.castAdd _ (Fin.natAdd m (0 : Fin 1))

noncomputable def ancW (q : Anc l) : Fin (NW m l) := Fin.natAdd (m + 1) (eA l q)

variable {m l}

lemma inW_val (j : Fin m) : (inW m l j).val = j.val := rfl
lemma outW_val : (outW m l).val = m := rfl
lemma ancW_val (q : Anc l) : (ancW m l q).val = m + 1 + (eA l q).val := rfl

lemma inW_inj {j j' : Fin m} (h : inW m l j = inW m l j') : j = j' := by
  apply Fin.ext; have := congrArg Fin.val h; simpa [inW_val] using this

lemma ancW_inj {q q' : Anc l} (h : ancW m l q = ancW m l q') : q = q' := by
  have := congrArg Fin.val h
  simp only [ancW_val] at this
  exact (eA l).injective (Fin.ext (by omega))

lemma inW_ne_out (j : Fin m) : inW m l j ≠ outW m l := by
  intro h; have := congrArg Fin.val h; simp [inW_val, outW_val] at this; omega

lemma inW_ne_anc (j : Fin m) (q : Anc l) : inW m l j ≠ ancW m l q := by
  intro h; have := congrArg Fin.val h; simp [inW_val, ancW_val] at this; omega

lemma out_ne_anc (q : Anc l) : outW m l ≠ ancW m l q := by
  intro h; have := congrArg Fin.val h; simp [outW_val, ancW_val] at this; omega

/-- the assembled basis state: input `x`, output bit `b`, ancillas `v` -/
noncomputable def asm (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) : Qubits (NW m l) :=
  Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun k => v ((eA l).symm k))

lemma asm_in (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) (j : Fin m) :
    asm x b v (inW m l j) = x j := by
  simp [asm, inW, Fin.append_left]

lemma asm_out (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) : asm x b v (outW m l) = b := by
  simp [asm, outW, Fin.append_left, Fin.append_right]

lemma asm_anc (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) (q : Anc l) :
    asm x b v (ancW m l q) = v q := by
  simp [asm, ancW, Fin.append_right]

/-- every wire is an input, the output or an ancilla -/
lemma wire_cases (w : Fin (NW m l)) :
    (∃ j, w = inW m l j) ∨ w = outW m l ∨ ∃ q, w = ancW m l q := by
  refine Fin.addCases (fun w1 => ?_) (fun k => ?_) w
  · refine Fin.addCases (fun j => ?_) (fun o => ?_) w1
    · exact Or.inl ⟨j, rfl⟩
    · right; left
      have : o = 0 := Subsingleton.elim _ _
      subst this; rfl
  · right; right
    refine ⟨(eA l).symm k, ?_⟩
    simp [ancW]

lemma asm_ext (x x' : Fin m → Bool) (b b' : Bool) (v v' : Anc l → Bool) (hx : x = x') (hb : b = b')
    (hv : v = v') : asm (l := l) x b v = asm x' b' v' := by
  subst hx hb hv; rfl

lemma state_eq (z : Qubits (NW m l)) (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool)
    (hx : ∀ j, z (inW m l j) = x j) (hb : z (outW m l) = b) (hv : ∀ q, z (ancW m l q) = v q) :
    z = asm x b v := by
  funext w
  rcases wire_cases w with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
  · rw [asm_in, hx]
  · rw [asm_out, hb]
  · rw [asm_anc, hv]

/-- the number of tree nodes -/
lemma card_node : Fintype.card (Node l) ≤ 2 * 2 ^ l := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have hr : ∀ r : Fin (l + 1), (∑ j : Fin (2 ^ l), if j.val < 2 ^ (l - r.val) then 1 else 0) =
      2 ^ (l - r.val) := by
    intro r
    have hle : 2 ^ (l - r.val) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    rw [← Finset.card_filter, Fin.card_filter_val_lt]
    exact min_eq_right hle
  simp only [hr]
  -- `∑_{r ≤ l} 2^{l-r} ≤ 2·2^l`
  have key : ∀ L : ℕ, ∑ r : Fin (L + 1), 2 ^ (L - r.val) = 2 * 2 ^ L - 1 := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.coe_castSucc, Fin.val_last, Nat.sub_self, pow_zero]
      have : ∀ r : Fin (L + 1), 2 ^ (L + 1 - r.val) = 2 * 2 ^ (L - r.val) := by
        intro r
        rw [show L + 1 - r.val = (L - r.val) + 1 by have := r.isLt; omega, pow_succ]; ring
      simp only [this, ← Finset.mul_sum, ih]
      have : 1 ≤ 2 * 2 ^ L := by have := Nat.two_pow_pos L; omega
      rw [pow_succ]
      omega
  rw [key]
  omega

end wires

end L3

namespace L3

section tree

variable {m l : ℕ}

lemma pow_sub_le (l r : ℕ) : 2 ^ (l - r) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

/-- the node `(r, j)` -/
def nd (r j : ℕ) (hr : r ≤ l) (hj : j < 2 ^ (l - r)) : Node l :=
  ⟨(⟨r, by omega⟩, ⟨j, lt_of_lt_of_le hj (pow_sub_le l r)⟩), hj⟩

@[simp] lemma nd_eq_iff (r j r' j' : ℕ) (hr : r ≤ l) (hj : j < 2 ^ (l - r)) (hr' : r' ≤ l)
    (hj' : j' < 2 ^ (l - r')) : nd r j hr hj = nd r' j' hr' hj' ↔ r = r' ∧ j = j' := by
  simp [nd, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

@[simp] lemma inW_eq_iff (j j' : Fin m) : inW m l j = inW m l j' ↔ j = j' :=
  ⟨inW_inj, fun h => h ▸ rfl⟩

@[simp] lemma ancW_eq_iff (q q' : Anc l) : ancW m l q = ancW m l q' ↔ q = q' :=
  ⟨ancW_inj, fun h => h ▸ rfl⟩

@[simp] lemma inW_eq_anc (j : Fin m) (q : Anc l) : inW m l j = ancW m l q ↔ False :=
  ⟨inW_ne_anc j q, False.elim⟩

@[simp] lemma anc_eq_inW (j : Fin m) (q : Anc l) : ancW m l q = inW m l j ↔ False :=
  ⟨fun h => inW_ne_anc j q h.symm, False.elim⟩

@[simp] lemma out_eq_anc (q : Anc l) : outW m l = ancW m l q ↔ False :=
  ⟨out_ne_anc q, False.elim⟩

@[simp] lemma anc_eq_out (q : Anc l) : ancW m l q = outW m l ↔ False :=
  ⟨fun h => out_ne_anc q h.symm, False.elim⟩

@[simp] lemma inW_eq_out (j : Fin m) : inW m l j = outW m l ↔ False :=
  ⟨inW_ne_out j, False.elim⟩

@[simp] lemma out_eq_inW (j : Fin m) : outW m l = inW m l j ↔ False :=
  ⟨fun h => inW_ne_out j h.symm, False.elim⟩

variable (m l)

/-- leaf of an input bit -/
def lfi (hml : m ≤ 2 ^ l) (j : Fin m) : Node l := nd 0 j.val (Nat.zero_le _) (by simp; omega)

/-- leaf `j` -/
def lf (j : Fin (2 ^ l)) : Node l := nd 0 j.val (Nat.zero_le _) (by simp)

lemma lfi_eq (hml : m ≤ 2 ^ l) (j : Fin m) : lfi m l hml j = lf l ⟨j.val, by omega⟩ := rfl

/-- children and parent at merge level `i + 1` -/
def chHi (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd i.val (2 * j.val + 1) (by omega) (by
    have := j.isLt
    rw [show l - i.val = (l - (i.val + 1)) + 1 by have := i.isLt; omega, pow_succ]; omega)

def chLo (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd i.val (2 * j.val) (by omega) (by
    have := j.isLt
    rw [show l - i.val = (l - (i.val + 1)) + 1 by have := i.isLt; omega, pow_succ]; omega)

def par (i : Fin l) (j : Fin (2 ^ (l - (i.val + 1)))) : Node l :=
  nd (i.val + 1) j.val (by omega) j.isLt

def root : Node l := nd l 0 le_rfl (by simp)

variable (M : ℕ) (hml : m ≤ 2 ^ l)

noncomputable def LA : List (RG (NW m l)) :=
  (List.finRange m).map (fun j => RG.cx (inW m l j) (ancW m l (false, lfi m l hml j)))

noncomputable def LB : List (RG (NW m l)) :=
  (List.finRange m).flatMap (fun j =>
    if M.testBit j.val then [RG.cx (inW m l j) (ancW m l (true, lfi m l hml j))] else [])

noncomputable def LC : List (RG (NW m l)) :=
  (List.finRange (2 ^ l)).map (fun j => RG.x (ancW m l (M.testBit j.val, lf l j)))

noncomputable def MA (i : Fin l) : List (RG (NW m l)) :=
  (List.finRange (2 ^ (l - (i.val + 1)))).flatMap (fun j =>
    [RG.ccx (ancW m l (false, chHi l i j)) (ancW m l (false, chLo l i j)) (ancW m l (false, par l i j)),
     RG.cx (ancW m l (true, chHi l i j)) (ancW m l (true, par l i j))])

noncomputable def MB (i : Fin l) : List (RG (NW m l)) :=
  (List.finRange (2 ^ (l - (i.val + 1)))).map (fun j =>
    RG.ccx (ancW m l (false, chHi l i j)) (ancW m l (true, chLo l i j)) (ancW m l (true, par l i j)))

noncomputable def OUTL : List (RG (NW m l)) := [RG.cx (ancW m l (true, root l)) (outW m l)]

noncomputable def FWD : List (List (RG (NW m l))) :=
  [LA m l hml, LB m l M hml, LC m l M] ++ (List.finRange l).flatMap (fun i => [MA m l i, MB m l i])

end tree

end L3

namespace L3

section ok

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma nodup_pw {N : ℕ} (P : Fin N → Fin N → Prop) (h : ∀ a b, a ≠ b → P a b) :
    (List.finRange N).Pairwise P :=
  (List.nodup_finRange N).imp (fun hab => h _ _ hab)

lemma LA_ok : LayerOK (LA m l hml) := by
  constructor
  · intro g hg
    simp only [LA, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact inW_ne_anc j _
  · unfold LA
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [lfi]

lemma LB_ok : LayerOK (LB m l M hml) := by
  constructor
  · intro g hg
    simp only [LB, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj; exact inW_ne_anc j _
    · simp at hj
  · unfold LB
    rw [List.pairwise_flatMap]
    constructor
    · intro a _; split_ifs <;> simp
    · apply nodup_pw
      intro a b hab x hx y hy
      split_ifs at hx hy <;> simp only [List.mem_singleton, List.not_mem_nil] at hx hy
      subst hx hy
      rw [Set.disjoint_left]
      intro w h1 h2
      simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp_all [lfi]

lemma LC_ok : LayerOK (LC m l M) := by
  constructor
  · intro g hg
    simp only [LC, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    trivial
  · unfold LC
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    simp [RG.wires, lf, hab']


lemma MA_ok (i : Fin l) : LayerOK (MA m l i) := by
  constructor
  · intro g hg
    simp only [MA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨j, rfl | rfl⟩ := hg
    · refine ⟨?_, ?_, ?_⟩ <;> simp [chHi, chLo, par]
    · show ancW m l (true, chHi l i j) ≠ ancW m l (true, par l i j)
      simp [chHi, par]
  · unfold MA
    rw [List.pairwise_flatMap]
    constructor
    · intro j _
      refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by simp at h) List.Pairwise.nil)
      intro y hy
      simp only [List.mem_singleton] at hy
      subst hy
      rw [Set.disjoint_left]
      intro w h1 h2
      simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> simp_all
    · apply nodup_pw
      intro a b hab x hx y hy
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rw [Set.disjoint_left]
      intro w h1 h2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 <;>
        rcases h1 with rfl | rfl | rfl <;>
        simp_all [chHi, chLo, par] <;> omega

lemma MB_ok (i : Fin l) : LayerOK (MB m l i) := by
  constructor
  · intro g hg
    simp only [MB, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    refine ⟨?_, ?_, ?_⟩ <;> simp [chHi, chLo, par]
  · unfold MB
    rw [List.pairwise_map]
    apply nodup_pw
    intro a b hab
    have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
    rw [Set.disjoint_left]
    intro w h1 h2
    simp only [RG.wires, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl | rfl <;>
      simp_all [chHi, chLo, par] <;> omega

lemma OUTL_ok : LayerOK (OUTL m l) := by
  constructor
  · intro g hg
    simp only [OUTL, List.mem_singleton] at hg
    subst hg
    exact (out_ne_anc _).symm
  · simp [OUTL]

lemma FWD_ok : ∀ gs ∈ FWD m l M hml, LayerOK gs := by
  intro gs hgs
  simp only [FWD, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
    List.mem_finRange, true_and] at hgs
  rcases hgs with (rfl | rfl | rfl) | ⟨i, rfl | rfl⟩
  · exact LA_ok m l hml
  · exact LB_ok m l M hml
  · exact LC_ok m l M
  · exact MA_ok m l i
  · exact MB_ok m l i

end ok

end L3

namespace L3

section evalsec

variable {m l : ℕ}

lemma any_key {α : Type} [DecidableEq α] {N : ℕ} (key : Fin N → α) (c : Fin N → Bool) (q : α)
    (j0 : Fin N) (hj0 : key j0 = q) (hinj : ∀ j, key j = q → j = j0) :
    (List.finRange N).any (fun j => decide (key j = q) && c j) = c j0 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    rw [← hinj j hj.1]; exact hj.2
  · intro h
    exact ⟨j0, List.mem_finRange _, by simp [hj0, h]⟩

lemma any_key_none {α : Type} [DecidableEq α] {N : ℕ} (key : Fin N → α) (c : Fin N → Bool) (q : α)
    (h : ∀ j, key j ≠ q) : (List.finRange N).any (fun j => decide (key j = q) && c j) = false := by
  rw [List.any_eq_false]
  intro j _
  simp [h j]

lemma any_none' {n : ℕ} (gs : List (RG n)) (w : Fin n) (z : Qubits n) (h : ∀ g ∈ gs, g.targ ≠ w) :
    gs.any (fun g => decide (g.targ = w) && g.ctrl z) = false := by
  rw [List.any_eq_false]
  intro g hg
  simp [h g hg]

/-- one layer on an assembled state whose targets are all ancillas -/
lemma fold_asm (gs : List (RG (NW m l))) (hok : LayerOK gs) (x : Fin m → Bool) (b : Bool)
    (v v' : Anc l → Bool) (htg : ∀ g ∈ gs, ∃ q, g.targ = ancW m l q)
    (hv : ∀ q, xor (v q) (gs.any (fun g => decide (g.targ = ancW m l q) && g.ctrl (asm x b v))) = v' q) :
    gs.foldl (fun z g => g.fn z) (asm x b v) = asm x b v' := by
  apply state_eq
  · intro j
    rw [fold_layer gs hok, asm_in, any_none']
    · simp
    · intro g hg he
      obtain ⟨q, hq⟩ := htg g hg
      rw [hq] at he
      exact inW_ne_anc j q he.symm
  · rw [fold_layer gs hok, asm_out, any_none']
    · simp
    · intro g hg he
      obtain ⟨q, hq⟩ := htg g hg
      rw [hq] at he
      exact out_ne_anc q he.symm
  · intro q
    rw [fold_layer gs hok, asm_anc]
    exact hv q

/-- the padded input bits -/
def bx (x : Fin m → Bool) (t : ℕ) : Bool := if h : t < m then x ⟨t, h⟩ else false

lemma nd_eq_mk (r' j' : ℕ) (hr : r' ≤ l) (hj : j' < 2 ^ (l - r')) (r : Fin (l + 1)) (jj : Fin (2 ^ l))
    (hp : jj.val < 2 ^ (l - r.val)) :
    nd r' j' hr hj = (⟨(r, jj), hp⟩ : Node l) ↔ r' = r.val ∧ j' = jj.val := by
  simp [nd, Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff]

variable (m l) (M : ℕ) (hml : m ≤ 2 ^ l)

/-- ancillas after the first leaf layer -/
def vA (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.1 = false ∧ q.2.1.1.val = 0 then bx x q.2.1.2.val else false

lemma LA_eval (x : Fin m → Bool) (b : Bool) :
    (LA m l hml).foldl (fun z g => g.fn z) (asm x b (fun _ => false)) = asm x b (vA m l x) := by
  apply fold_asm _ (LA_ok m l hml)
  · intro g hg
    simp only [LA, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [LA, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, asm_in,
      Bool.false_xor]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = false ∧ r.val = 0 ∧ jj.val < m
    · obtain ⟨rfl, hr, hjm⟩ := hq
      rw [any_key (fun j => (false, lfi m l hml j)) x _ ⟨jj.val, hjm⟩]
      · simp [vA, bx, hr, hjm]
      · simp [lfi, nd_eq_mk, hr]
      · intro j hj
        simp only [Prod.mk.injEq, true_and, lfi, nd_eq_mk] at hj
        exact Fin.ext hj.2
    · rw [any_key_none]
      · simp only [vA]
        split_ifs with h2
        · have : ¬ jj.val < m := fun h3 => hq ⟨h2.1, h2.2, h3⟩
          simp [bx, this]
        · rfl
      · intro j hj
        simp only [Prod.mk.injEq, lfi, nd_eq_mk] at hj
        exact hq ⟨hj.1.symm, hj.2.1.symm, hj.2.2 ▸ j.isLt⟩


lemma any_ite_single {n : ℕ} (c : Bool) (g : RG n) (P : RG n → Bool) :
    (if c then [g] else []).any P = (c && P g) := by
  cases c <;> simp

/-- ancillas after the second leaf layer -/
def vB (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val = 0 then (if q.1 then (bx x q.2.1.2.val && M.testBit q.2.1.2.val) else bx x q.2.1.2.val)
  else false

lemma LB_eval (x : Fin m → Bool) (b : Bool) :
    (LB m l M hml).foldl (fun z g => g.fn z) (asm x b (vA m l x)) = asm x b (vB m l M x) := by
  apply fold_asm _ (LB_ok m l M hml)
  · intro g hg
    simp only [LB, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj; exact ⟨_, rfl⟩
    · simp at hj
  · intro q
    simp only [LB, List.any_flatMap, any_ite_single, RG.targ, RG.ctrl, ancW_eq_iff, asm_in]
    have e : ∀ j : Fin m, (M.testBit j.val && (decide ((true, lfi m l hml j) = q) && x j)) =
        (decide ((true, lfi m l hml j) = q) && (M.testBit j.val && x j)) := by
      intro j; cases M.testBit j.val <;> cases decide ((true, lfi m l hml j) = q) <;> rfl
    simp only [e]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = true ∧ r.val = 0 ∧ jj.val < m
    · obtain ⟨rfl, hr, hjm⟩ := hq
      rw [any_key (fun j => (true, lfi m l hml j)) (fun j => M.testBit j.val && x j) _ ⟨jj.val, hjm⟩]
      · simp only [vA, vB, bx, hr, hjm, dif_pos, if_true, Bool.false_xor, true_and,
          Bool.true_eq_false, false_and, if_false, Bool.xor_false]
        exact Bool.and_comm _ _
      · simp [lfi, nd_eq_mk, hr]
      · intro j hj
        simp only [Prod.mk.injEq, true_and, lfi, nd_eq_mk] at hj
        exact Fin.ext hj.2
    · rw [any_key_none]
      · simp only [vA, vB, Bool.xor_false]
        by_cases hr : r.val = 0
        · cases c
          · simp [hr]
          · have : ¬ jj.val < m := fun h3 => hq ⟨rfl, hr, h3⟩
            simp [hr, bx, this]
        · simp [hr]
      · intro j hj
        simp only [Prod.mk.injEq, lfi, nd_eq_mk] at hj
        exact hq ⟨hj.1.symm, hj.2.1.symm, hj.2.2 ▸ j.isLt⟩

/-- the summaries up to level `R` -/
def vR (R : ℕ) (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val ≤ R then
    (if q.1 then LV (bx x) M.testBit q.2.1.1.val q.2.1.2.val
      else EV (bx x) M.testBit q.2.1.1.val q.2.1.2.val)
  else false

lemma LC_eval (x : Fin m → Bool) (b : Bool) :
    (LC m l M).foldl (fun z g => g.fn z) (asm x b (vB m l M x)) = asm x b (vR m l M 0 x) := by
  apply fold_asm _ (LC_ok m l M)
  · intro g hg
    simp only [LC, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [LC, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, Bool.and_true]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = M.testBit jj.val ∧ r.val = 0
    · obtain ⟨rfl, hr⟩ := hq
      have e : (List.finRange (2 ^ l)).any (fun j => decide ((M.testBit j.val, lf l j) =
          (M.testBit jj.val, (⟨(r, jj), hp⟩ : Node l)))) = true := by
        rw [List.any_eq_true]
        exact ⟨jj, List.mem_finRange _, by simp [lf, nd_eq_mk, hr]⟩
      rw [e]
      simp only [vB, vR, hr, le_refl, if_true, EV_zero, LV_zero]
      cases h : M.testBit jj.val <;> cases hbx : bx x jj.val <;> simp [h, hbx]
    · have e : (List.finRange (2 ^ l)).any (fun j => decide ((M.testBit j.val, lf l j) =
          (c, (⟨(r, jj), hp⟩ : Node l)))) = false := by
        rw [List.any_eq_false]
        intro j _
        simp only [decide_eq_true_eq, Prod.mk.injEq, lf, nd_eq_mk]
        rintro ⟨h1, h2, h3⟩
        apply hq
        refine ⟨?_, h2.symm⟩
        have : j = jj := Fin.ext h3
        subst this; exact h1.symm
      rw [e, Bool.xor_false]
      simp only [vB, vR]
      by_cases hr : r.val = 0
      · have hc : c ≠ M.testBit jj.val := fun h => hq ⟨h, hr⟩
        simp only [hr, le_refl, if_true, EV_zero, LV_zero]
        cases c <;> cases h : M.testBit jj.val <;> simp_all
      · have : ¬ r.val ≤ 0 := by omega
        simp [hr, this]


lemma any_or_split {α : Type} (l : List α) (p q : α → Bool) :
    l.any (fun a => p a || q a) = (l.any p || l.any q) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.any_cons, ih]
    cases p a <;> cases q a <;> simp

/-- the ancillas between the two merge layers of level `i + 1` -/
def vMid (i : ℕ) (x : Fin m → Bool) (q : Anc l) : Bool :=
  if q.2.1.1.val = i + 1 then
    (if q.1 then LV (bx x) M.testBit i (2 * q.2.1.2.val + 1)
      else EV (bx x) M.testBit (i + 1) q.2.1.2.val)
  else vR m l M i x q

lemma MA_eval (i : Fin l) (x : Fin m → Bool) (b : Bool) :
    (MA m l i).foldl (fun z g => g.fn z) (asm x b (vR m l M i.val x)) = asm x b (vMid m l M i.val x) := by
  apply fold_asm _ (MA_ok m l i)
  · intro g hg
    simp only [MA, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hg
    obtain ⟨j, rfl | rfl⟩ := hg <;> exact ⟨_, rfl⟩
  · intro q
    simp only [MA, List.any_flatMap, List.any_cons, List.any_nil, Bool.or_false, RG.targ, RG.ctrl,
      ancW_eq_iff, asm_anc]
    rw [any_or_split]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hr : r.val = i.val + 1
    · have hj0 : jj.val < 2 ^ (l - (i.val + 1)) := by rw [← hr]; exact hp
      set j0 : Fin (2 ^ (l - (i.val + 1))) := ⟨jj.val, hj0⟩
      have hkeyF : ∀ j : Fin (2 ^ (l - (i.val + 1))), ((false, par l i j) = (c, (⟨(r, jj), hp⟩ : Node l)))
          ↔ c = false ∧ j = j0 := by
        intro j
        simp only [Prod.mk.injEq, par, nd_eq_mk, j0, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1.symm, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1.symm, hr.symm, h3⟩
      have hkeyT : ∀ j : Fin (2 ^ (l - (i.val + 1))), ((true, par l i j) = (c, (⟨(r, jj), hp⟩ : Node l)))
          ↔ c = true ∧ j = j0 := by
        intro j
        simp only [Prod.mk.injEq, par, nd_eq_mk, j0, Fin.ext_iff]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1.symm, h3⟩
        · rintro ⟨h1, h3⟩; exact ⟨h1.symm, hr.symm, h3⟩
      have hvR : vR m l M i.val x (c, ⟨(r, jj), hp⟩) = false := by
        unfold vR; rw [if_neg]; show ¬ r.val ≤ i.val; omega
      rw [hvR, Bool.false_xor]
      cases c
      · rw [any_key (fun j => (false, par l i j)) _ _ j0 ((hkeyF j0).mpr ⟨rfl, rfl⟩)
          (fun j hj => ((hkeyF j).mp hj).2)]
        rw [any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          have := ((hkeyT j).mp hj).1; simp at this)]
        simp only [Bool.or_false, vMid, hr, if_true, Bool.false_eq_true, if_false, vR, chHi, chLo, nd,
          le_refl, EV_succ]
        rfl
      · rw [any_key_none (fun j => (false, par l i j)) _ _ (fun j hj => by
          have := ((hkeyF j).mp hj).1; simp at this)]
        rw [any_key (fun j => (true, par l i j)) _ _ j0 ((hkeyT j0).mpr ⟨rfl, rfl⟩)
          (fun j hj => ((hkeyT j).mp hj).2)]
        simp only [Bool.false_or, vMid, hr, if_true, vR, chHi, nd, le_refl]
        rfl
    · rw [any_key_none (fun j => (false, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj; exact hr hj.2.1.symm),
        any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj; exact hr hj.2.1.symm)]
      simp only [Bool.or_false, Bool.xor_false, vMid, hr, if_false]

lemma MB_eval (i : Fin l) (x : Fin m → Bool) (b : Bool) :
    (MB m l i).foldl (fun z g => g.fn z) (asm x b (vMid m l M i.val x)) =
      asm x b (vR m l M (i.val + 1) x) := by
  apply fold_asm _ (MB_ok m l i)
  · intro g hg
    simp only [MB, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    exact ⟨_, rfl⟩
  · intro q
    simp only [MB, List.any_map, Function.comp_def, RG.targ, RG.ctrl, ancW_eq_iff, asm_anc]
    rcases q with ⟨c, ⟨⟨r, jj⟩, hp⟩⟩
    by_cases hq : c = true ∧ r.val = i.val + 1
    · obtain ⟨rfl, hr⟩ := hq
      have hj0 : jj.val < 2 ^ (l - (i.val + 1)) := by rw [← hr]; exact hp
      set j0 : Fin (2 ^ (l - (i.val + 1))) := ⟨jj.val, hj0⟩
      rw [any_key (fun j => (true, par l i j)) _ _ j0 (by simp [par, nd_eq_mk, j0, hr])
        (fun j hj => by
          simp only [Prod.mk.injEq, true_and, par, nd_eq_mk] at hj
          exact Fin.ext hj.2)]
      have h1 : i.val ≠ i.val + 1 := by omega
      simp only [vMid, vR, hr, if_true, chHi, chLo, nd, h1, if_false, le_refl, Bool.false_eq_true,
        LV_succ]
      first | rfl | simp
    · rw [any_key_none (fun j => (true, par l i j)) _ _ (fun j hj => by
          simp only [Prod.mk.injEq, par, nd_eq_mk] at hj
          exact hq ⟨hj.1.symm, hj.2.1.symm⟩)]
      rw [Bool.xor_false]
      simp only [vMid, vR]
      by_cases hr : r.val = i.val + 1
      · have hc : c = false := by
          cases c
          · rfl
          · exact absurd ⟨rfl, hr⟩ hq
        subst hc
        simp [hr]
      · by_cases hle : r.val ≤ i.val
        · have : r.val ≤ i.val + 1 := by omega
          simp [hr, hle, this]
        · have : ¬ r.val ≤ i.val + 1 := by omega
          simp [hr, hle, this]

end evalsec

end L3

namespace L3

section chain

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma leaf_eval (x : Fin m → Bool) (b : Bool) :
    evalL [LA m l hml, LB m l M hml, LC m l M] (asm x b (fun _ => false)) = asm x b (vR m l M 0 x) := by
  show (LC m l M).foldl (fun z g => g.fn z) ((LB m l M hml).foldl (fun z g => g.fn z)
    ((LA m l hml).foldl (fun z g => g.fn z) (asm x b (fun _ => false)))) = _
  rw [LA_eval, LB_eval, LC_eval]

lemma merge_eval (x : Fin m → Bool) (b : Bool) :
    ∀ k, k ≤ l → evalL (((List.finRange l).take k).flatMap (fun i => [MA m l i, MB m l i]))
      (asm x b (vR m l M 0 x)) = asm x b (vR m l M k x) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have hkl : k < l := hk
    rw [List.take_succ, List.flatMap_append, evalL_append, ih (le_of_lt hkl)]
    have hget : (List.finRange l)[k]? = some ⟨k, hkl⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hkl)]
      simp
    rw [hget]
    show (MB m l ⟨k, hkl⟩).foldl (fun z g => g.fn z) ((MA m l ⟨k, hkl⟩).foldl (fun z g => g.fn z)
      (asm x b (vR m l M k x))) = _
    rw [MA_eval m l M ⟨k, hkl⟩ x b, MB_eval m l M ⟨k, hkl⟩ x b]

lemma fwd_eval (x : Fin m → Bool) (b : Bool) :
    evalL (FWD m l M hml) (asm x b (fun _ => false)) = asm x b (vR m l M l x) := by
  unfold FWD
  rw [evalL_append, leaf_eval]
  have := merge_eval m l M x b l le_rfl
  rwa [List.take_of_length_le (by simp)] at this

lemma out_eval (x : Fin m → Bool) (b : Bool) (v : Anc l → Bool) :
    evalL [OUTL m l] (asm x b v) = asm x (xor b (v (true, root l))) v := by
  show (OUTL m l).foldl (fun z g => g.fn z) (asm x b v) = _
  apply state_eq
  · intro j
    rw [fold_layer _ (OUTL_ok m l), asm_in, any_none']
    · simp
    · intro g hg; simp only [OUTL, List.mem_singleton] at hg; subst hg; simp [RG.targ]
  · rw [fold_layer _ (OUTL_ok m l), asm_out]
    simp [OUTL, RG.targ, RG.ctrl, asm_anc]
  · intro q
    rw [fold_layer _ (OUTL_ok m l), asm_anc, any_none']
    · simp
    · intro g hg; simp only [OUTL, List.mem_singleton] at hg; subst hg; simp [RG.targ]

/-- the whole clean circuit -/
noncomputable def TOT : List (List (RG (NW m l))) :=
  FWD m l M hml ++ [OUTL m l] ++ (FWD m l M hml).reverse

lemma TOT_ok : ∀ gs ∈ TOT m l M hml, LayerOK gs := by
  intro gs hgs
  simp only [TOT, List.mem_append, List.mem_reverse, List.mem_singleton] at hgs
  rcases hgs with (h | rfl) | h
  · exact FWD_ok m l M hml gs h
  · exact OUTL_ok m l
  · exact FWD_ok m l M hml gs h

lemma TOT_eval (x : Fin m → Bool) (b : Bool) :
    evalL (TOT m l M hml) (asm x b (fun _ => false)) =
      asm x (xor b (vR m l M l x (true, root l))) (fun _ => false) := by
  unfold TOT
  rw [evalL_append, evalL_append, fwd_eval, out_eval, ← fwd_eval m l M hml x]
  exact evalL_reverse _ (FWD_ok m l M hml) _

include hml in
/-- the root summary is the threshold function -/
lemma root_val (hm : 1 ≤ m) (hM : M < 2 ^ m) (x : Fin m → Bool) :
    vR m l M l x (true, root l) = thresh m M x := by
  have h1 : (root l).1.1.val = l := rfl
  have h2 : (root l).1.2.val = 0 := rfl
  simp only [vR, h1, h2, le_refl, if_true, LV, thresh]
  rw [blk_root, blk_root]
  have hx : ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bx x t) = intVal x := by
    unfold bx; exact sum_bits m l hml x
  have hMl : M < 2 ^ (2 ^ l) := lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) hml)
  rw [hx, sum_testBit M _ hMl]

end chain

end L3

namespace L3

section final

lemma two_pow_clog_lt (m : ℕ) (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m < 2 * m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have : m = 1 := by omega
    subst this; simp
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < m by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma sum_pair {α β : Type} (L : List α) (A B : α → List β) :
    ((L.flatMap (fun i => [A i, B i])).map List.length).sum =
      (L.map (fun i => (A i).length + (B i).length)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]

lemma geom_fin (l : ℕ) : ∑ i : Fin l, 2 ^ (l - (i.val + 1)) < 2 ^ l := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ (l - (i + 1))) l]
  have : ∑ i ∈ Finset.range l, 2 ^ (l - (i + 1)) = ∑ i ∈ Finset.range l, 2 ^ (l - 1 - i) := by
    apply Finset.sum_congr rfl; intro i _; congr 1; omega
  rw [this, Finset.sum_range_reflect (fun i => 2 ^ i) l]
  have := geom_lt (fun _ => 1) (fun _ => le_refl _) l
  simpa using this

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

lemma FWD_length : (FWD m l M hml).length = 2 * l + 3 := by
  simp [FWD, List.length_flatMap]; ring

lemma FWD_size : ((FWD m l M hml).map List.length).sum ≤ 2 * m + 4 * 2 ^ l := by
  unfold FWD
  rw [List.map_append, List.sum_append]
  have hLA : (LA m l hml).length = m := by simp [LA]
  have hLB : (LB m l M hml).length ≤ m := by
    unfold LB
    rw [List.length_flatMap]
    calc ((List.finRange m).map (fun j => (if M.testBit j.val then
          [RG.cx (inW m l j) (ancW m l (true, lfi m l hml j))] else []).length)).sum
        ≤ ((List.finRange m).map (fun _ => 1)).sum := by
          apply List.sum_le_sum; intro j _; split_ifs <;> simp
      _ = m := by simp
  have hLC : (LC m l M).length = 2 ^ l := by simp [LC]
  have hM : (((List.finRange l).flatMap (fun i => [MA m l i, MB m l i])).map List.length).sum =
      ∑ i : Fin l, 3 * 2 ^ (l - (i.val + 1)) := by
    rw [sum_pair, Fin.sum_univ_def]
    congr 1
    apply List.map_congr_left
    intro i _
    simp [MA, MB, List.length_flatMap]
    ring
  rw [hM, ← Finset.mul_sum]
  have := geom_fin l
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hLA, hLC]
  omega

lemma TOT_depth : (mkLC (TOT m l M hml)).depth = 4 * l + 7 := by
  rw [mkLC_depth]
  simp [TOT, FWD_length]; ring

lemma TOT_size : (mkLC (TOT m l M hml)).size ≤ 4 * m + 8 * 2 ^ l + 1 := by
  refine le_trans (mkLC_size _) ?_
  simp only [TOT, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := FWD_size m l M hml
  simp only [OUTL, List.length_singleton]
  omega

lemma main_case (hm : 1 ≤ m) (hM : M < 2 ^ m) :
    ∃ a : ℕ, ∃ c : LayeredCircuit QuantumLTF.Membership.gatesRev (m + 1 + a),
      CleanlyComputes c (thresh m M) ∧
      (c.depth : ℝ) ≤ 21 * (1 + Real.logb 2 m) ∧ (c.size : ℝ) ≤ 21 * m ∧ (a : ℝ) ≤ 21 * m := by
  set l := Nat.clog 2 m with hl
  have hml : m ≤ 2 ^ l := Nat.le_pow_clog (by norm_num) m
  have hlt := two_pow_clog_lt m hm
  rw [← hl] at hlt
  refine ⟨Fintype.card (Anc l), mkLC (TOT m l M hml), ?_, ?_, ?_, ?_⟩
  · intro x b
    rw [mkLC_unitary _ (TOT_ok m l M hml), act_permMat_ket]
    have e : threshIdx (a := Fintype.card (Anc l)) x b = asm x b (fun _ => false) := rfl
    rw [e, TOT_eval, root_val m l M hml hm hM]
    rfl
  · rw [TOT_depth]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlog0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm1
    have hll : (l : ℝ) ≤ Real.logb 2 m + 1 := by
      rcases Nat.eq_zero_or_pos l with h0 | hpos
      · rw [h0]; push_cast; linarith
      · have h1 : 2 ^ (l - 1) < m := by
          have : 2 * 2 ^ (l - 1) = 2 ^ l := by rw [← pow_succ']; congr 1; omega
          omega
        have h2 : ((l - 1 : ℕ) : ℝ) ≤ Real.logb 2 m := by
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
          rw [Real.rpow_natCast]
          exact_mod_cast h1.le
        have : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        linarith
    push_cast
    nlinarith
  · have := TOT_size m l M hml
    have h2 : (mkLC (TOT m l M hml)).size ≤ 21 * m := by omega
    exact_mod_cast h2
  · have hc : Fintype.card (Anc l) = 2 * Fintype.card (Node l) := by
      simp [Anc, Fintype.card_prod]
    have h2 : Fintype.card (Anc l) ≤ 21 * m := by
      have := card_node (l := l)
      omega
    exact_mod_cast h2

end final

end L3

namespace L3

/-! ## Material for Theorem 8 -/

section t8base

variable (m l : ℕ) (M : ℕ) (hml : m ≤ 2 ^ l)

include hml in
lemma root_val' (hM : M < 2 ^ (2 ^ l)) (x : Fin m → Bool) :
    vR m l M l x (true, root l) = thresh m M x := by
  have h1 : (root l).1.1.val = l := rfl
  have h2 : (root l).1.2.val = 0 := rfl
  simp only [vR, h1, h2, le_refl, if_true, LV, thresh]
  rw [blk_root, blk_root]
  have hx : ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bx x t) = intVal x := by
    unfold bx; exact sum_bits m l hml x
  rw [hx, sum_testBit M _ hM]

/-- the comparator acts on assembled states by xor-ing the threshold into the output -/
lemma TOT_act (hM : M < 2 ^ (2 ^ l)) (x : Fin m → Bool) (b : Bool) :
    evalL (TOT m l M hml) (asm x b (fun _ => false)) = asm x (xor b (thresh m M x)) (fun _ => false) := by
  rw [TOT_eval, root_val' m l M hml hM]

end t8base

/-! ## Relabeling reversible gates along an injective wire map -/

section relabel

variable {n N : ℕ} (φ : Fin n → Fin N)

def RG.map : RG n → RG N
  | RG.x t => RG.x (φ t)
  | RG.cx c t => RG.cx (φ c) (φ t)
  | RG.ccx c₁ c₂ t => RG.ccx (φ c₁) (φ c₂) (φ t)

variable {φ}

lemma RG.map_targ (g : RG n) : (g.map φ).targ = φ g.targ := by cases g <;> rfl

lemma RG.map_ctrl (g : RG n) (z : Qubits N) : (g.map φ).ctrl z = g.ctrl (z ∘ φ) := by
  cases g <;> rfl

lemma RG.map_wires (g : RG n) : (g.map φ).wires = φ '' g.wires := by
  cases g <;> simp [RG.map, RG.wires, Set.image_insert_eq]

lemma RG.map_valid (hφ : Function.Injective φ) (g : RG n) (hg : g.Valid) : (g.map φ).Valid := by
  cases g with
  | x t => trivial
  | cx c t => exact fun h => hg (hφ h)
  | ccx c₁ c₂ t => exact ⟨fun h => hg.1 (hφ h), fun h => hg.2.1 (hφ h), fun h => hg.2.2 (hφ h)⟩

lemma RG.map_fn (hφ : Function.Injective φ) (g : RG n) (z : Qubits N) :
    (g.map φ).fn z = fun w => if w = φ g.targ then xor (z w) (g.ctrl (z ∘ φ)) else z w := by
  funext w
  unfold RG.fn
  rw [RG.map_targ, RG.map_ctrl]
  by_cases hw : w = φ g.targ
  · subst hw; simp
  · rw [Function.update_of_ne hw, if_neg hw]

lemma RG.map_fn_comp (hφ : Function.Injective φ) (g : RG n) (z : Qubits N) :
    (g.map φ).fn z ∘ φ = g.fn (z ∘ φ) := by
  funext w
  rw [Function.comp_apply, RG.map_fn hφ]
  unfold RG.fn
  by_cases hw : w = g.targ
  · subst hw; simp
  · simp only [Function.update_of_ne hw, Function.comp_apply]
    rw [if_neg (fun h => hw (hφ h))]

lemma RG.map_fn_off (hφ : Function.Injective φ) (g : RG n) (z : Qubits N) (w : Fin N)
    (hw : w ∉ Set.range φ) : (g.map φ).fn z w = z w := by
  rw [RG.map_fn hφ]
  simp only
  rw [if_neg (fun h => hw ⟨_, h.symm⟩)]

lemma layerOK_map (hφ : Function.Injective φ) (gs : List (RG n)) (h : LayerOK gs) :
    LayerOK (gs.map (RG.map φ)) := by
  constructor
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact RG.map_valid hφ g' (h.1 g' hg')
  · rw [List.pairwise_map]
    refine h.2.imp ?_
    intro a b hab
    rw [RG.map_wires, RG.map_wires]
    exact (Set.disjoint_image_iff hφ).mpr hab

/-- relabeled layers -/
def mapL (ls : List (List (RG n))) : List (List (RG N)) := ls.map (fun gs => gs.map (RG.map φ))

lemma evalL_map_comp (hφ : Function.Injective φ) (ls : List (List (RG n))) (z : Qubits N) :
    evalL (mapL (φ := φ) ls) z ∘ φ = evalL ls (z ∘ φ) := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    have h1 : evalL (mapL (φ := φ) (gs :: ls)) z =
        evalL (mapL (φ := φ) ls) ((gs.map (RG.map φ)).foldl (fun z g => g.fn z) z) := rfl
    have h2 : evalL (gs :: ls) (z ∘ φ) = evalL ls (gs.foldl (fun z g => g.fn z) (z ∘ φ)) := rfl
    rw [h1, h2, ih]
    congr 1
    clear h1 h2 ih
    induction gs generalizing z with
    | nil => rfl
    | cons g gs ih2 =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih2, RG.map_fn_comp hφ]

lemma evalL_map_off (hφ : Function.Injective φ) (ls : List (List (RG n))) (z : Qubits N) (w : Fin N)
    (hw : w ∉ Set.range φ) : evalL (mapL (φ := φ) ls) z w = z w := by
  apply evalL_untouched
  intro gs hgs g hg hwg
  simp only [mapL, List.mem_map] at hgs
  obtain ⟨gs', _, rfl⟩ := hgs
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  rw [RG.map_wires] at hwg
  obtain ⟨u, _, hu⟩ := hwg
  exact hw ⟨u, hu⟩

lemma mapL_ok (hφ : Function.Injective φ) (ls : List (List (RG n))) (h : ∀ gs ∈ ls, LayerOK gs) :
    ∀ gs ∈ mapL (φ := φ) ls, LayerOK gs := by
  intro gs hgs
  simp only [mapL, List.mem_map] at hgs
  obtain ⟨gs', hgs', rfl⟩ := hgs
  exact layerOK_map hφ gs' (h gs' hgs')

lemma mapL_append (l₁ l₂ : List (List (RG n))) : mapL (φ := φ) (l₁ ++ l₂) = mapL (φ := φ) l₁ ++ mapL (φ := φ) l₂ := by
  simp [mapL]

lemma mapL_length (ls : List (List (RG n))) : (mapL (φ := φ) ls).length = ls.length := by
  simp [mapL]

lemma mapL_size (ls : List (List (RG n))) :
    ((mapL (φ := φ) ls).map List.length).sum = (ls.map List.length).sum := by
  simp [mapL, Function.comp_def]

end relabel

end L3

namespace L3

section gq

lemma toff_eq : RG.toffMat = gToffoliMat 2 := by
  ext y z
  simp only [RG.toffMat, gToffoliMat, Matrix.of_apply, Function.eq_update_iff]
  have hl : (Fin.last 2) = 2 := rfl
  congr 1
  apply propext
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hl, h2]
      congr 1
      simp only [Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
      cases z 0 <;> cases z 1 <;> rfl
    · intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact absurd rfl hi
  · rintro ⟨h2, hrest⟩
    refine ⟨hrest 0 (by decide), hrest 1 (by decide), ?_⟩
    rw [hl] at h2
    rw [h2]
    congr 1
    simp only [Fin.forall_fin_two, Fin.castSucc_zero, Fin.castSucc_one]
    cases z 0 <;> cases z 1 <;> rfl

lemma rev_sub_q : QuantumLTF.Membership.gatesRev ⊆ gqncGateSet := by
  intro g hg
  simp only [QuantumLTF.Membership.gatesRev, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gqncGateSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hg with rfl | rfl | rfl
  · right; left; rfl
  · right; right; right; right; right; left; rfl
  · right; right; right; right; right; right; right
    show (⟨3, Matrix.of fun y z => if y 0 = z 0 ∧ y 1 = z 1 ∧ y 2 = xor (z 2) (z 0 && z 1) then (1 : ℂ) else 0⟩ : Gate) =
      gToffoli 2
    unfold gToffoli
    congr 1
    exact toff_eq

variable {n : ℕ}

def convApp (g : GateApp QuantumLTF.Membership.gatesRev n) : GateApp gqncGateSet n :=
  ⟨g.gate, rev_sub_q g.mem, g.wires⟩

def convLayer (L : Layer QuantumLTF.Membership.gatesRev n) : Layer gqncGateSet n :=
  ⟨L.gates.map convApp, by rw [List.pairwise_map]; exact L.disjoint⟩

def convLC (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) : LayeredCircuit gqncGateSet n :=
  c.map convLayer

lemma convLC_unitary (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) :
    (convLC c).unitary = c.unitary := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit Circuit.unitary convLC
  congr 2
  simp only [List.map_map, Function.comp_def, convLayer, convApp, List.map_flatten]

lemma convLC_depth (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) :
    (convLC c).depth = c.depth := by simp [convLC, LayeredCircuit.depth]

lemma convLC_size (c : LayeredCircuit QuantumLTF.Membership.gatesRev n) :
    (convLC c).size = c.size := by
  simp [convLC, LayeredCircuit.size, convLayer, Function.comp_def]

lemma lc_unitary_append {S : Set Gate} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.unitary (c₁ ++ c₂) = c₂.unitary * c₁.unitary := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit Circuit.unitary
  simp [List.map_append, List.flatten_append, List.reverse_append, List.prod_append]

lemma lc_depth_append {S : Set Gate} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.depth (c₁ ++ c₂) = c₁.depth + c₂.depth := by
  simp [LayeredCircuit.depth]

lemma lc_size_append {S : Set Gate} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.size (c₁ ++ c₂) = c₁.size + c₂.size := by
  simp [LayeredCircuit.size]

/-- a single-qubit gate of the set on wire `w` -/
def mk1 (M : Matrix Bool Bool ℂ) (hM : Gate.ofMatrix1 M ∈ gqncGateSet) (w : Fin n) :
    GateApp gqncGateSet n :=
  ⟨Gate.ofMatrix1 M, hM, ⟨![w], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

/-- a two-qubit gate of the set on wires `c, t` -/
def mk2 (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : Gate.ofMatrix2 M ∈ gqncGateSet)
    (c t : Fin n) (h : c ≠ t) : GateApp gqncGateSet n :=
  ⟨Gate.ofMatrix2 M, hM, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

lemma mk1_range (M : Matrix Bool Bool ℂ) (hM : Gate.ofMatrix1 M ∈ gqncGateSet) (w : Fin n) :
    Set.range (mk1 M hM w).wires = {w} := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : ∀ b : Fin 1, (![w] : Fin 1 → Fin n) b = w := fun b => Matrix.cons_val_fin_one w ![] b
    exact Set.mem_singleton_iff.mpr (h1 a)
  · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩

lemma mk2_range (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : Gate.ofMatrix2 M ∈ gqncGateSet)
    (c t : Fin n) (h : c ≠ t) : Set.range (mk2 M hM c t h).wires = {c, t} := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    show (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n))
    have : ∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma mk1_diag (d : Bool → ℂ) (hM : Gate.ofMatrix1 (Matrix.diagonal d) ∈ gqncGateSet) (w : Fin n) :
    embedOp (mk1 (Matrix.diagonal d) hM w).gate.mat (mk1 (Matrix.diagonal d) hM w).wires =
      Matrix.diagonal (fun z => d (z w)) := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk1 (Matrix.diagonal d) hM w).wires → y a = z a then
      Matrix.diagonal d (y w) (z w) else 0) = Matrix.diagonal (fun z => d (z w)) y z
  simp only [mk1_range, Set.mem_singleton_iff, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a, ¬a = w → y a = z a
    · rw [if_pos h1]
      have : y w ≠ z w := by
        intro h2; apply hyz; funext a; by_cases ha : a = w
        · rw [ha]; exact h2
        · exact h1 a ha
      simp [this]
    · rw [if_neg h1]

lemma mk2_diag (d : Bool × Bool → ℂ) (hM : Gate.ofMatrix2 (Matrix.diagonal d) ∈ gqncGateSet)
    (c t : Fin n) (h : c ≠ t) :
    embedOp (mk2 (Matrix.diagonal d) hM c t h).gate.mat (mk2 (Matrix.diagonal d) hM c t h).wires =
      Matrix.diagonal (fun z => d (z c, z t)) := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk2 (Matrix.diagonal d) hM c t h).wires → y a = z a then
      Matrix.diagonal d (y c, y t) (z c, z t) else 0) = Matrix.diagonal (fun z => d (z c, z t)) y z
  simp only [mk2_range, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a, ¬a = c ∧ ¬a = t → y a = z a
    · rw [if_pos h1]
      have : (y c, y t) ≠ (z c, z t) := by
        intro h2
        simp only [Prod.mk.injEq] at h2
        apply hyz; funext a
        by_cases hac : a = c
        · rw [hac]; exact h2.1
        · by_cases hat : a = t
          · rw [hat]; exact h2.2
          · exact h1 a ⟨hac, hat⟩
      simp [this]
    · rw [if_neg h1]

open Classical in
/-- a layer from gate applications (empty if they overlap) -/
noncomputable def mkLayerQ (gs : List (GateApp gqncGateSet n)) : Layer gqncGateSet n :=
  if h : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) then ⟨gs, h⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayerQ_gates (gs : List (GateApp gqncGateSet n))
    (h : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) :
    (mkLayerQ gs).gates = gs := by
  unfold mkLayerQ; rw [dif_pos h]

lemma single_layer_unitary (L : Layer gqncGateSet n) :
    LayeredCircuit.unitary [L] = Circuit.unitary L.gates := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit
  simp

end gq

end L3

namespace L3

section layout

variable (m l : ℕ)

/-- ancilla labels of Theorem 8: address bits, four indicators, four comparator registers -/
abbrev AncT := Fin m ⊕ Fin 4 ⊕ (Fin 4 × (Unit ⊕ Anc l))

noncomputable instance instDecAncT : DecidableEq (AncT m l) := Classical.decEq _

abbrev aT := Fintype.card (AncT m l)

noncomputable def eT : AncT m l ≃ Fin (aT m l) := Fintype.equivFin (AncT m l)

def sysW : Fin (1 + aT m l) := Fin.castAdd _ (0 : Fin 1)

noncomputable def ancT (q : AncT m l) : Fin (1 + aT m l) := Fin.natAdd 1 (eT m l q)

noncomputable def asmT (s : Bool) (v : AncT m l → Bool) : Qubits (1 + aT m l) :=
  Fin.append (fun _ : Fin 1 => s) (fun k => v ((eT m l).symm k))

variable {m l}

lemma asmT_sys (s : Bool) (v : AncT m l → Bool) : asmT m l s v (sysW m l) = s := by
  simp [asmT, sysW, Fin.append_left]

lemma asmT_anc (s : Bool) (v : AncT m l → Bool) (q : AncT m l) : asmT m l s v (ancT m l q) = v q := by
  simp [asmT, ancT, Fin.append_right]

lemma ancT_inj {q q' : AncT m l} (h : ancT m l q = ancT m l q') : q = q' := by
  have := congrArg Fin.val h
  simp only [ancT, Fin.val_natAdd] at this
  exact (eT m l).injective (Fin.ext (by omega))

@[simp] lemma ancT_eq_iff (q q' : AncT m l) : ancT m l q = ancT m l q' ↔ q = q' :=
  ⟨ancT_inj, fun h => h ▸ rfl⟩

lemma sys_ne_anc (q : AncT m l) : sysW m l ≠ ancT m l q := by
  intro h; have := congrArg Fin.val h; simp [sysW, ancT] at this; omega

@[simp] lemma sys_eq_anc (q : AncT m l) : sysW m l = ancT m l q ↔ False := ⟨sys_ne_anc q, False.elim⟩
@[simp] lemma anc_eq_sys (q : AncT m l) : ancT m l q = sysW m l ↔ False :=
  ⟨fun h => sys_ne_anc q h.symm, False.elim⟩

lemma wireT_cases (w : Fin (1 + aT m l)) : w = sysW m l ∨ ∃ q, w = ancT m l q := by
  refine Fin.addCases (fun o => ?_) (fun k => ?_) w
  · left; have : o = 0 := Subsingleton.elim _ _; subst this; rfl
  · right; exact ⟨(eT m l).symm k, by simp [ancT]⟩

lemma stateT_eq (z : Qubits (1 + aT m l)) (s : Bool) (v : AncT m l → Bool)
    (hs : z (sysW m l) = s) (hv : ∀ q, z (ancT m l q) = v q) : z = asmT m l s v := by
  funext w
  rcases wireT_cases w with rfl | ⟨q, rfl⟩
  · rw [asmT_sys, hs]
  · rw [asmT_anc, hv]

/-- named ancillas -/
noncomputable def addrW (j : Fin m) : Fin (1 + aT m l) := ancT m l (Sum.inl j)
noncomputable def indW (j : Fin 4) : Fin (1 + aT m l) := ancT m l (Sum.inr (Sum.inl j))
noncomputable def outK (k : Fin 4) : Fin (1 + aT m l) := ancT m l (Sum.inr (Sum.inr (k, Sum.inl ())))
noncomputable def wsK (k : Fin 4) (q : Anc l) : Fin (1 + aT m l) :=
  ancT m l (Sum.inr (Sum.inr (k, Sum.inr q)))

/-- the wire map of comparator `k` -/
noncomputable def phiK (k : Fin 4) (u : Fin (NW m l)) : Fin (1 + aT m l) :=
  if h : u.val < m then addrW ⟨u.val, h⟩
  else if h2 : u.val = m then outK k
  else wsK k ((eA l).symm ⟨u.val - (m + 1), by
    have hu : u.val < m + 1 + Fintype.card (Anc l) := u.isLt
    omega⟩)

lemma phiK_in (k : Fin 4) (j : Fin m) : phiK k (inW m l j) = addrW j := by
  unfold phiK
  rw [dif_pos (show (inW m l j).val < m by rw [inW_val]; exact j.isLt)]
  rfl

lemma phiK_out (k : Fin 4) : phiK k (outW m l) = outK k := by
  unfold phiK
  rw [dif_neg (show ¬ (outW m l).val < m by rw [outW_val]; omega),
    dif_pos (show (outW m l).val = m from outW_val)]

lemma phiK_anc (k : Fin 4) (q : Anc l) : phiK k (ancW m l q) = wsK k q := by
  unfold phiK
  rw [dif_neg (show ¬ (ancW m l q).val < m by rw [ancW_val]; omega),
    dif_neg (show ¬ (ancW m l q).val = m by rw [ancW_val]; omega)]
  congr 1
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [ancW_val]

lemma phiK_inj (k : Fin 4) : Function.Injective (phiK (m := m) (l := l) k) := by
  intro u v huv
  rcases wire_cases u with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩ <;>
    rcases wire_cases v with ⟨j', rfl⟩ | rfl | ⟨q', rfl⟩ <;>
    simp only [phiK_in, phiK_out, phiK_anc, addrW, outK, wsK, ancT_eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at huv <;>
    first | rfl | (subst huv; rfl) | (obtain ⟨-, rfl⟩ := huv; rfl) | exact absurd huv (by simp)

lemma comp_phiK (k : Fin 4) (s : Bool) (v : AncT m l → Bool) :
    asmT m l s v ∘ phiK k = asm (fun j => v (Sum.inl j)) (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
      (fun q => v (Sum.inr (Sum.inr (k, Sum.inr q)))) := by
  apply state_eq
  · intro j; simp [phiK_in, addrW, asmT_anc]
  · simp [phiK_out, outK, asmT_anc]
  · intro q; simp [phiK_anc, wsK, asmT_anc]

lemma phiK_range (k : Fin 4) (w : Fin (1 + aT m l)) :
    w ∈ Set.range (phiK (m := m) (l := l) k) ↔
      (∃ j, w = addrW j) ∨ w = outK k ∨ ∃ q, w = wsK k q := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases wire_cases u with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
    · left; exact ⟨j, phiK_in k j⟩
    · right; left; exact phiK_out k
    · right; right; exact ⟨q, phiK_anc k q⟩
  · rintro (⟨j, rfl⟩ | rfl | ⟨q, rfl⟩)
    · exact ⟨_, phiK_in k j⟩
    · exact ⟨_, phiK_out k⟩
    · exact ⟨_, phiK_anc k q⟩

end layout

end L3

namespace L3

section classical

variable (m l : ℕ) (hml : m ≤ 2 ^ l)

/-- comparator `k` with threshold `M` on the Theorem 8 register -/
noncomputable def CMP (k : Fin 4) (M : ℕ) : List (List (RG (1 + aT m l))) :=
  mapL (φ := phiK (m := m) (l := l) k) (TOT m l M hml)

lemma CMP_ok (k : Fin 4) (M : ℕ) : ∀ gs ∈ CMP m l hml k M, LayerOK gs :=
  mapL_ok (phiK_inj k) _ (TOT_ok m l M hml)

variable {m l}

/-- one comparator on a register whose workspace is clean -/
lemma CMP_act (k : Fin 4) (M : ℕ) (hM : M < 2 ^ (2 ^ l)) (s : Bool) (v : AncT m l → Bool)
    (hws : ∀ q, v (Sum.inr (Sum.inr (k, Sum.inr q))) = false) :
    evalL (CMP m l hml k M) (asmT m l s v) =
      asmT m l s (Function.update v (Sum.inr (Sum.inr (k, Sum.inl ())))
        (xor (v (Sum.inr (Sum.inr (k, Sum.inl ())))) (thresh m M (fun j => v (Sum.inl j))))) := by
  have hcomp : asmT m l s v ∘ phiK k = asm (fun j => v (Sum.inl j)) (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
      (fun _ => false) := by
    rw [comp_phiK]; congr 1; funext q; exact hws q
  have hev : evalL (CMP m l hml k M) (asmT m l s v) ∘ phiK k =
      asm (fun j => v (Sum.inl j)) (xor (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
        (thresh m M (fun j => v (Sum.inl j)))) (fun _ => false) := by
    unfold CMP
    rw [evalL_map_comp (phiK_inj k), hcomp, TOT_act m l M hml hM]
  apply stateT_eq
  · rw [CMP, evalL_map_off (phiK_inj k)]
    · exact asmT_sys s v
    · rw [phiK_range]
      rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrW, outK, wsK] at *
  · intro q
    rcases q with j | e | ⟨kk, u⟩
    · have := congrFun hev (inW m l j)
      simp only [Function.comp_apply, phiK_in, asm_in] at this
      rw [show ancT m l (Sum.inl j) = addrW j from rfl, this, Function.update_apply, if_neg (by simp)]
    · rw [CMP, evalL_map_off (phiK_inj k), asmT_anc, Function.update_apply, if_neg (by simp)]
      rw [phiK_range]
      rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrW, outK, wsK] at *
    · by_cases hk : kk = k
      · subst hk
        rcases u with ⟨⟩ | q
        · have := congrFun hev (outW m l)
          simp only [Function.comp_apply, phiK_out, asm_out] at this
          rw [show ancT m l (Sum.inr (Sum.inr (kk, Sum.inl ()))) = outK kk from rfl, this,
            Function.update_self]
        · have := congrFun hev (ancW m l q)
          simp only [Function.comp_apply, phiK_anc, asm_anc] at this
          rw [show ancT m l (Sum.inr (Sum.inr (kk, Sum.inr q))) = wsK kk q from rfl, this,
            Function.update_apply, if_neg (by simp), hws q]
      · rw [CMP, evalL_map_off (phiK_inj k), asmT_anc, Function.update_apply, if_neg (by simp [hk])]
        rw [phiK_range]
        rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrW, outK, wsK, hk] at *

end classical

end L3

namespace L3

section classical2

variable {m l : ℕ}

/-- the two indicator layers -/
noncomputable def IND1 : List (RG (1 + aT m l)) :=
  [RG.cx (outK 0) (indW 0), RG.cx (outK 1) (indW 1), RG.cx (outK 2) (indW 2), RG.x (indW 3)]

noncomputable def IND2 : List (RG (1 + aT m l)) :=
  [RG.cx (outK 0) (indW 1), RG.cx (outK 1) (indW 2), RG.cx (outK 2) (indW 3)]

lemma IND1_ok : LayerOK (IND1 (m := m) (l := l)) := by
  constructor
  · intro g hg
    simp only [IND1, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [RG.Valid, outK, indW]
  · simp only [IND1, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, RG.wires]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      simp [Set.disjoint_left, outK, indW, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      decide

lemma IND2_ok : LayerOK (IND2 (m := m) (l := l)) := by
  constructor
  · intro g hg
    simp only [IND2, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [RG.Valid, outK, indW]
  · simp only [IND2, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, RG.wires]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp [Set.disjoint_left, outK, indW, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
      decide

/-- the clean input with address `x` -/
def vC (x : Fin m → Bool) : AncT m l → Bool := Sum.elim x (fun _ => false)

/-- ancillas after computing thresholds and indicators -/
def vL (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncT m l → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl e) =>
      if e = 0 then t₀ else if e = 1 then xor t₁ t₀ else if e = 2 then xor t₂ t₁ else !t₂
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

/-- ancillas after the three comparators -/
def vT (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncT m l → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

variable (hml : m ≤ 2 ^ l)

/-- the classical part `L` -/
noncomputable def LL (M₀ M₁ M₂ : ℕ) : List (List (RG (1 + aT m l))) :=
  CMP m l hml 0 M₀ ++ CMP m l hml 1 M₁ ++ CMP m l hml 2 M₂ ++ [IND1, IND2]

lemma LL_ok (M₀ M₁ M₂ : ℕ) : ∀ gs ∈ LL hml M₀ M₁ M₂, LayerOK gs := by
  intro gs hgs
  simp only [LL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with ((h | h) | h) | rfl | rfl
  · exact CMP_ok m l hml 0 M₀ gs h
  · exact CMP_ok m l hml 1 M₁ gs h
  · exact CMP_ok m l hml 2 M₂ gs h
  · exact IND1_ok
  · exact IND2_ok

lemma cmps_act (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (x : Fin m → Bool) (s : Bool) :
    evalL (CMP m l hml 0 M₀ ++ CMP m l hml 1 M₁ ++ CMP m l hml 2 M₂) (asmT m l s (vC x)) =
      asmT m l s (vT (thresh m M₀ x) (thresh m M₁ x) (thresh m M₂ x) x) := by
  rw [evalL_append, evalL_append]
  rw [CMP_act hml 0 M₀ h₀ s (vC x) (fun q => rfl)]
  rw [CMP_act hml 1 M₁ h₁ s _ (fun q => by simp [Function.update_apply, vC])]
  rw [CMP_act hml 2 M₂ h₂ s _ (fun q => by simp [Function.update_apply, vC])]
  congr 1
  funext q
  rcases q with j | e | ⟨k, u⟩
  · simp [Function.update_apply, vC, vT]
  · simp [Function.update_apply, vC, vT]
  · rcases u with ⟨⟩ | q
    · fin_cases k <;> simp [Function.update_apply, vC, vT]
    · simp [Function.update_apply, vC, vT]

/-- ancillas after the first indicator layer -/
def vI1 (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncT m l → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl e) => if e = 0 then t₀ else if e = 1 then t₁ else if e = 2 then t₂ else true
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

lemma ind1_act (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    IND1.foldl (fun z g => g.fn z) (asmT m l s (vT t₀ t₁ t₂ x)) = asmT m l s (vI1 t₀ t₁ t₂ x) := by
  apply stateT_eq
  · rw [fold_layer _ IND1_ok]
    simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_sys]
  · intro q
    rw [fold_layer _ IND1_ok]
    rcases q with j | e | ⟨k, u⟩
    · simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]
    · fin_cases e <;> simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]
    · rcases u with ⟨⟩ | q
      · fin_cases k <;> simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]
      · simp [IND1, RG.targ, RG.ctrl, outK, indW, asmT_anc, vT, vI1]

lemma ind2_act (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    IND2.foldl (fun z g => g.fn z) (asmT m l s (vI1 t₀ t₁ t₂ x)) = asmT m l s (vL t₀ t₁ t₂ x) := by
  apply stateT_eq
  · rw [fold_layer _ IND2_ok]
    simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_sys]
  · intro q
    rw [fold_layer _ IND2_ok]
    rcases q with j | e | ⟨k, u⟩
    · simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL]
    · fin_cases e <;> simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL] <;>
        cases t₀ <;> cases t₁ <;> cases t₂ <;> rfl
    · rcases u with ⟨⟩ | q
      · fin_cases k <;> simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL]
      · simp [IND2, RG.targ, RG.ctrl, outK, indW, asmT_anc, vI1, vL]

lemma ind_act (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    evalL [IND1, IND2] (asmT m l s (vT t₀ t₁ t₂ x)) = asmT m l s (vL t₀ t₁ t₂ x) := by
  show IND2.foldl (fun z g => g.fn z) (IND1.foldl (fun z g => g.fn z) (asmT m l s (vT t₀ t₁ t₂ x))) = _
  rw [ind1_act, ind2_act]

lemma LL_act (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (x : Fin m → Bool) (s : Bool) :
    evalL (LL hml M₀ M₁ M₂) (asmT m l s (vC x)) =
      asmT m l s (vL (thresh m M₀ x) (thresh m M₁ x) (thresh m M₂ x) x) := by
  unfold LL
  rw [evalL_append, cmps_act hml M₀ M₁ M₂ h₀ h₁ h₂, ind_act]

end classical2

end L3

namespace L3

section quantum

variable {m l : ℕ}

lemma memZ : Gate.ofMatrix1 pauliZ ∈ gqncGateSet := by simp [gqncGateSet]
lemma memS : Gate.ofMatrix1 phaseS ∈ gqncGateSet := by simp [gqncGateSet]
lemma memSdg : Gate.ofMatrix1 phaseSdg ∈ gqncGateSet := by simp [gqncGateSet]
lemma memCZ : Gate.ofMatrix2 cz ∈ gqncGateSet := by simp [gqncGateSet]
lemma memH : Gate.ofMatrix1 hadamard ∈ gqncGateSet := by simp [gqncGateSet]

/-- phase functions of the diagonal gates -/
def phZ (b : Bool) : ℂ := if b then -1 else 1
def phS (b : Bool) : ℂ := if b then Complex.I else 1
def phSdg (b : Bool) : ℂ := if b then -Complex.I else 1
def phCZ (p : Bool × Bool) : ℂ := if p.1 && p.2 then -1 else 1

lemma embZ {n : ℕ} (w : Fin n) : embedOp (mk1 pauliZ memZ w).gate.mat (mk1 pauliZ memZ w).wires =
    Matrix.diagonal (fun z => phZ (z w)) := mk1_diag (fun b => if b then -1 else 1) memZ w
lemma embS {n : ℕ} (w : Fin n) : embedOp (mk1 phaseS memS w).gate.mat (mk1 phaseS memS w).wires =
    Matrix.diagonal (fun z => phS (z w)) := mk1_diag (fun b => if b then Complex.I else 1) memS w
lemma embSdg {n : ℕ} (w : Fin n) : embedOp (mk1 phaseSdg memSdg w).gate.mat (mk1 phaseSdg memSdg w).wires =
    Matrix.diagonal (fun z => phSdg (z w)) := mk1_diag (fun b => if b then -Complex.I else 1) memSdg w
lemma embCZ {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    embedOp (mk2 cz memCZ c t h).gate.mat (mk2 cz memCZ c t h).wires =
    Matrix.diagonal (fun z => phCZ (z c, z t)) := mk2_diag (fun p => if p.1 && p.2 then -1 else 1) memCZ c t h

lemma indW_ne (a b : Fin 4) (h : a ≠ b) : indW (m := m) (l := l) a ≠ indW b := by
  simp [indW, h]

lemma indW_ne_sys (a : Fin 4) : indW (m := m) (l := l) a ≠ sysW m l := by
  simp [indW]

noncomputable def SEL1 : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk1 pauliZ memZ (indW 1), mk1 phaseSdg memSdg (indW 2), mk1 phaseS memS (indW 3)]
noncomputable def SEL1d : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk1 pauliZ memZ (indW 1), mk1 phaseS memS (indW 2), mk1 phaseSdg memSdg (indW 3)]
noncomputable def SEL2 : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk2 cz memCZ (indW 2) (sysW m l) (indW_ne_sys 2)]
noncomputable def SEL3 : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ [mk2 cz memCZ (indW 3) (sysW m l) (indW_ne_sys 3)]

lemma pw3 {n : ℕ} (M₁ M₂ M₃ : Matrix Bool Bool ℂ) (h₁ : Gate.ofMatrix1 M₁ ∈ gqncGateSet)
    (h₂ : Gate.ofMatrix1 M₂ ∈ gqncGateSet) (h₃ : Gate.ofMatrix1 M₃ ∈ gqncGateSet) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [mk1 M₁ h₁ a, mk1 M₂ h₂ b, mk1 M₃ h₃ c].Pairwise
      (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, mk1_range, Set.disjoint_singleton]
  refine ⟨⟨hab, hac⟩, hbc, ?_⟩
  intro _ h; exact h.elim

/-- the phase of `SELECT` on a basis state -/
noncomputable def selPh (z : Qubits (1 + aT m l)) : ℂ :=
  phZ (z (indW 1)) * phSdg (z (indW 2)) * phS (z (indW 3)) *
    phCZ (z (indW 2), z (sysW m l)) * phCZ (z (indW 3), z (sysW m l))

noncomputable def selPhd (z : Qubits (1 + aT m l)) : ℂ :=
  phZ (z (indW 1)) * phS (z (indW 2)) * phSdg (z (indW 3)) *
    phCZ (z (indW 2), z (sysW m l)) * phCZ (z (indW 3), z (sysW m l))

lemma sel_unitary : LayeredCircuit.unitary [SEL1 (m := m) (l := l), SEL2, SEL3] =
    Matrix.diagonal (selPh (m := m) (l := l)) := by
  have e : ([SEL1 (m := m) (l := l), SEL2, SEL3] : LayeredCircuit gqncGateSet (1 + aT m l)) =
      [SEL1] ++ [SEL2] ++ [SEL3] := rfl
  rw [e, lc_unitary_append, lc_unitary_append, single_layer_unitary, single_layer_unitary,
    single_layer_unitary]
  unfold SEL1 SEL2 SEL3
  rw [mkLayerQ_gates _ (pw3 _ _ _ _ _ _ _ _ _ (indW_ne 1 2 (by decide)) (indW_ne 1 3 (by decide))
      (indW_ne 2 3 (by decide))),
    mkLayerQ_gates _ (by simp), mkLayerQ_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.cons_append,
    List.singleton_append]
  rw [embZ, embSdg, embS, embCZ, embCZ]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [selPh]
  ring

lemma seld_unitary : LayeredCircuit.unitary [SEL3 (m := m) (l := l), SEL2, SEL1d] =
    Matrix.diagonal (selPhd (m := m) (l := l)) := by
  have e : ([SEL3 (m := m) (l := l), SEL2, SEL1d] : LayeredCircuit gqncGateSet (1 + aT m l)) =
      [SEL3] ++ [SEL2] ++ [SEL1d] := rfl
  rw [e, lc_unitary_append, lc_unitary_append, single_layer_unitary, single_layer_unitary,
    single_layer_unitary]
  unfold SEL1d SEL2 SEL3
  rw [mkLayerQ_gates _ (pw3 _ _ _ _ _ _ _ _ _ (indW_ne 1 2 (by decide)) (indW_ne 1 3 (by decide))
      (indW_ne 2 3 (by decide))),
    mkLayerQ_gates _ (by simp), mkLayerQ_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.cons_append,
    List.singleton_append]
  rw [embZ, embSdg, embS, embCZ, embCZ]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [selPhd]
  ring

end quantum

end L3

namespace L3

section hadamard

variable {n : ℕ}

/-- the product of Hadamards on the wires `ws` -/
noncomputable def hadProd (ws : List (Fin n)) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => if ∀ w, w ∉ ws → y w = z w then (ws.map (fun w => hadamard (y w) (z w))).prod
    else 0

lemma embH (w : Fin n) : embedOp (mk1 hadamard memH w).gate.mat (mk1 hadamard memH w).wires =
    Matrix.of fun y z => if ∀ a, a ≠ w → y a = z a then hadamard (y w) (z w) else 0 := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk1 hadamard memH w).wires → y a = z a then
      hadamard (y w) (z w) else 0) = _
  simp only [mk1_range, Set.mem_singleton_iff, Matrix.of_apply]

lemma hadProd_cons (w : Fin n) (ws : List (Fin n)) (hw : w ∉ ws) :
    hadProd ws * embedOp (mk1 hadamard memH w).gate.mat (mk1 hadamard memH w).wires =
      hadProd (w :: ws) := by
  rw [embH]
  ext y z
  simp only [Matrix.mul_apply, hadProd, Matrix.of_apply]
  -- only `u = update z w b` contribute
  have hsum : ∀ u : Qubits n, ((if ∀ a, a ∉ ws → y a = u a then (ws.map (fun a => hadamard (y a) (u a))).prod
      else 0) * (if ∀ a, a ≠ w → u a = z a then hadamard (u w) (z w) else 0)) =
      if u = Function.update z w (u w) then
        ((if ∀ a, a ∉ ws → y a = u a then (ws.map (fun a => hadamard (y a) (u a))).prod else 0) *
          hadamard (u w) (z w)) else 0 := by
    intro u
    by_cases hu : u = Function.update z w (u w)
    · have hc : ∀ a, a ≠ w → u a = z a := by
        intro a ha
        rw [hu, Function.update_of_ne ha]
      rw [if_pos hu, if_pos hc]
    · have hc : ¬ ∀ a, a ≠ w → u a = z a := by
        intro h
        apply hu
        funext a
        by_cases ha : a = w
        · subst ha; simp
        · rw [Function.update_of_ne ha]; exact h a ha
      rw [if_neg hu, if_neg hc, mul_zero]
  simp only [hsum]
  rw [← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun u : Qubits n => u = Function.update z w (u w)) =
      Finset.univ.image (fun b : Bool => Function.update z w b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨u w, h.symm⟩
    · rintro ⟨b, rfl⟩; simp
  rw [hfil, Finset.sum_image (fun b _ b' _ h => by
    have := congrFun h w; simpa using this)]
  rw [Fintype.sum_bool]
  simp only [Function.update_self]
  -- the term with `b = y w` survives
  have hy : ∀ b : Bool, (∀ a, a ∉ ws → y a = Function.update z w b a) ↔
      (∀ a, a ∉ ws → a ≠ w → y a = z a) ∧ y w = b := by
    intro b
    constructor
    · intro h
      refine ⟨fun a ha haw => ?_, ?_⟩
      · have := h a ha; rwa [Function.update_of_ne haw] at this
      · have := h w hw; simpa using this
    · rintro ⟨h1, h2⟩ a ha
      by_cases haw : a = w
      · subst haw; simpa using h2
      · rw [Function.update_of_ne haw]; exact h1 a ha haw
  have hmap : ∀ b : Bool, (ws.map (fun a => hadamard (y a) (Function.update z w b a))) =
      ws.map (fun a => hadamard (y a) (z a)) := by
    intro b
    apply List.map_congr_left
    intro a ha
    have : a ≠ w := fun h => hw (h ▸ ha)
    rw [Function.update_of_ne this]
  simp only [hmap]
  have hcond : (∀ a, a ∉ w :: ws → y a = z a) ↔ (∀ a, a ∉ ws → a ≠ w → y a = z a) := by
    simp only [List.mem_cons, not_or]
    constructor
    · intro h a ha haw; exact h a ⟨haw, ha⟩
    · intro h a ha; exact h a ha.2 ha.1
  rw [List.map_cons, List.prod_cons]
  by_cases h1 : ∀ a, a ∉ ws → a ≠ w → y a = z a
  · rw [if_pos (hcond.mpr h1)]
    cases hyw : y w
    · have hT : ¬ (∀ a, a ∉ ws → y a = Function.update z w true a) := fun h => by
        have := ((hy true).mp h).2; rw [hyw] at this; exact Bool.false_ne_true this
      have hF : (∀ a, a ∉ ws → y a = Function.update z w false a) := (hy false).mpr ⟨h1, hyw⟩
      rw [if_neg hT, if_pos hF]
      ring
    · have hF : ¬ (∀ a, a ∉ ws → y a = Function.update z w false a) := fun h => by
        have := ((hy false).mp h).2; rw [hyw] at this; exact Bool.false_ne_true this.symm
      have hT : (∀ a, a ∉ ws → y a = Function.update z w true a) := (hy true).mpr ⟨h1, hyw⟩
      rw [if_pos hT, if_neg hF]
      ring
  · have hT : ¬ (∀ a, a ∉ ws → y a = Function.update z w true a) := fun h => h1 ((hy true).mp h).1
    have hF : ¬ (∀ a, a ∉ ws → y a = Function.update z w false a) := fun h => h1 ((hy false).mp h).1
    rw [if_neg (fun h => h1 (hcond.mp h)), if_neg hT, if_neg hF]
    ring

lemma hadProd_nil : hadProd ([] : List (Fin n)) = 1 := by
  ext y z
  simp only [hadProd, Matrix.of_apply, List.not_mem_nil, not_false_eq_true, forall_const,
    List.map_nil, List.prod_nil, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg (fun h' => h (funext h')), if_neg h]

lemma hadLayer_unitary (ws : List (Fin n)) (hnd : ws.Nodup) :
    Circuit.unitary (ws.map (fun w => mk1 hadamard memH w)) = hadProd ws.reverse := by
  unfold Circuit.unitary
  induction ws with
  | nil => simp [hadProd_nil]
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, List.map_map]
    rw [List.map_map] at ih
    rw [ih hnd.2]
    have := hadProd_cons w ws.reverse (by simpa using hnd.1)
    rw [this]
    -- `hadProd` does not depend on the order of the wires
    ext y z
    simp only [hadProd, Matrix.of_apply, List.mem_cons, List.mem_reverse, List.mem_append,
      List.mem_singleton, List.map_cons, List.map_append, List.map_reverse, List.prod_cons,
      List.prod_append, List.prod_reverse, List.map_nil, List.prod_nil, List.prod_singleton]
    by_cases h : ∀ a, ¬(a = w ∨ a ∈ ws) → y a = z a
    · rw [if_pos (by intro a ha; exact h a (by tauto)), if_pos (by intro a ha; exact h a (by tauto))]
      ring
    · rw [if_neg (by intro h'; exact h (fun a ha => h' a (by tauto))),
        if_neg (by intro h'; exact h (fun a ha => h' a (by tauto)))]

end hadamard

end L3

namespace L3

section intertw

variable {m l : ℕ}

/-- the clean basis state with address `x` and system bit `s` -/
noncomputable def emb (p : Qubits m × Bool) : Qubits (1 + aT m l) := asmT m l p.2 (vC p.1)

lemma emb_inj : Function.Injective (emb (m := m) (l := l)) := by
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  have hs : s = s' := by
    have := congrFun h (sysW m l); simpa [emb, asmT_sys] using this
  have hx : x = x' := by
    funext j
    have := congrFun h (ancT m l (Sum.inl j)); simpa [emb, asmT_anc, vC] using this
  rw [hs, hx]

/-- the isometry onto clean states -/
noncomputable def Emat : Matrix (Qubits (1 + aT m l)) (Qubits m × Bool) ℂ :=
  Matrix.of fun y p => if y = emb p then 1 else 0

/-- `U * E` and `E * B`, defined with variable factors so that the matrix product instance is fixed -/
noncomputable def UE (U : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ) :
    Matrix (Qubits (1 + aT m l)) (Qubits m × Bool) ℂ := U * Emat (m := m) (l := l)

noncomputable def EB (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) :
    Matrix (Qubits (1 + aT m l)) (Qubits m × Bool) ℂ := Emat (m := m) (l := l) * B

lemma mul_Emat_apply (U : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ) y p :
    UE U y p = U y (emb p) := by
  simp [UE, Matrix.mul_apply, Emat]

lemma UE_mul (U₁ U₂ : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ)
    (B₁ B₂ : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (h₁ : UE U₁ = EB B₁) (h₂ : UE U₂ = EB B₂) :
    UE (U₁ * U₂) = EB (B₁ * B₂) := by
  unfold UE EB at *
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc]

lemma Emat_mul_apply (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (y : Qubits (1 + aT m l)) p :
    EB (l := l) B y p = if h : ∃ p', y = emb p' then B (Classical.choose h) p else 0 := by
  simp only [EB, Matrix.mul_apply, Emat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos (Classical.choose_spec h)]
    · intro b _ hb
      rw [if_neg]
      intro hy
      exact hb (emb_inj (hy.symm.trans (Classical.choose_spec h)))
    · simp
  · apply Finset.sum_eq_zero
    intro p' _
    rw [if_neg (fun hy => h ⟨p', hy⟩)]

lemma Emat_mul_emb (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (p' p : Qubits m × Bool) :
    EB (l := l) B (emb p') p = B p' p := by
  rw [Emat_mul_apply, dif_pos ⟨p', rfl⟩]
  congr
  exact (emb_inj (Classical.choose_spec (⟨p', rfl⟩ : ∃ p'', emb (l := l) p' = emb p''))).symm

lemma Emat_mul_off (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (y : Qubits (1 + aT m l)) p
    (hy : ∀ p', y ≠ emb p') : EB (l := l) B y p = 0 := by
  rw [Emat_mul_apply, dif_neg (fun ⟨p', h⟩ => hy p' h)]

/-- a diagonal-on-clean-states operator -/
lemma intertw_diag (U : Matrix (Qubits (1 + aT m l)) (Qubits (1 + aT m l)) ℂ) (d : Qubits m × Bool → ℂ)
    (hU : ∀ y p, U y (emb p) = if y = emb p then d p else 0) :
    UE U = EB (l := l) (Matrix.diagonal d) := by
  refine Matrix.ext fun y p => ?_
  rw [mul_Emat_apply, hU]
  by_cases h : ∃ p', y = emb p'
  · obtain ⟨p', rfl⟩ := h
    refine Eq.trans ?_ (Emat_mul_emb (l := l) (Matrix.diagonal d) p' p).symm
    rw [Matrix.diagonal_apply]
    by_cases hp : p' = p
    · subst hp; simp
    · rw [if_neg (fun h => hp (emb_inj h)), if_neg hp]
  · rw [if_neg (fun h' => h ⟨p, h'⟩)]
    exact (Emat_mul_off (l := l) _ y p (fun p' h' => h ⟨p', h'⟩)).symm

/-- the Hadamard transform on the address register -/
noncomputable def HAA : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ :=
  Matrix.of fun p' p => if p'.2 = p.2 then ∏ j, hadamard (p'.1 j) (p.1 j) else 0

noncomputable def addrList : List (Fin (1 + aT m l)) := (List.finRange m).map addrW

lemma addrList_nodup : (addrList (m := m) (l := l)).Nodup := by
  unfold addrList
  apply List.Nodup.map _ (List.nodup_finRange m)
  intro a b h
  simpa [addrW] using h

lemma mem_addrList (w : Fin (1 + aT m l)) : w ∈ (addrList (m := m) (l := l)).reverse ↔ ∃ j, w = addrW j := by
  simp [addrList, eq_comm]

lemma emb_eq_iff_off (y : Qubits (1 + aT m l)) (p : Qubits m × Bool) :
    (∀ w, w ∉ (addrList (m := m) (l := l)).reverse → y w = emb p w) ↔
      y = emb (fun j => y (addrW j), p.2) := by
  constructor
  · intro h
    apply stateT_eq
    · rw [h _ (by rw [mem_addrList]; rintro ⟨j, hj⟩; simp [addrW] at hj)]
      simp [emb, asmT_sys]
    · intro q
      rcases q with j | q
      · rfl
      · rw [h _ (by rw [mem_addrList]; rintro ⟨j, hj⟩; simp [addrW] at hj)]
        simp [emb, asmT_anc, vC]
  · intro h w hw
    rw [mem_addrList] at hw
    rcases wireT_cases w with rfl | ⟨q, rfl⟩
    · rw [h]; simp [emb, asmT_sys]
    · rcases q with j | q
      · exact absurd ⟨j, rfl⟩ hw
      · rw [h]; simp [emb, asmT_anc, vC]

lemma HA_intertw : UE (hadProd (addrList (m := m) (l := l)).reverse) = EB (l := l) HAA := by
  refine Matrix.ext fun y p => ?_
  rw [mul_Emat_apply]
  simp only [hadProd, Matrix.of_apply]
  by_cases h : ∀ w, w ∉ (addrList (m := m) (l := l)).reverse → y w = emb p w
  · rw [if_pos h]
    have hy := (emb_eq_iff_off y p).mp h
    rw [hy, Emat_mul_emb]
    simp only [HAA, Matrix.of_apply, if_true]
    rw [List.map_reverse, List.prod_reverse, addrList, List.map_map, ← Fin.prod_univ_def]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Function.comp_apply]
    congr 1
    all_goals simp [emb, addrW, asmT_anc, vC]
  · rw [if_neg h]
    by_cases h2 : ∃ p', y = emb p'
    · obtain ⟨p', rfl⟩ := h2
      refine Eq.trans ?_ (Emat_mul_emb (l := l) HAA p' p).symm
      simp only [HAA, Matrix.of_apply]
      rw [if_neg]
      intro hs
      apply h
      intro w hw
      rw [mem_addrList] at hw
      rcases wireT_cases w with rfl | ⟨q, rfl⟩
      · simp [emb, asmT_sys, hs]
      · rcases q with j | q
        · exact absurd ⟨j, rfl⟩ hw
        · simp [emb, asmT_anc, vC]
    · exact (Emat_mul_off (l := l) HAA y p (fun p' h' => h2 ⟨p', h'⟩)).symm

lemma had_had (a c : Bool) : ∑ b, hadamard a b * hadamard b c = if a = c then 1 else 0 := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  cases a <;> cases c <;> simp [hadamard, Fintype.sum_bool] <;> linear_combination 2 * h2

lemma HAA_mul_self : HAA (m := m) * HAA (m := m) = 1 := by
  ext p'' p
  simp only [Matrix.mul_apply, HAA, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single p''.2]
  · simp only [if_true]
    by_cases hs : p''.2 = p.2
    · simp only [hs, if_true]
      have : ∑ x : Qubits m, (∏ j, hadamard (p''.1 j) (x j)) * ∏ j, hadamard (x j) (p.1 j) =
          ∏ j, ∑ b, hadamard (p''.1 j) b * hadamard b (p.1 j) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.prod_mul_distrib]
      rw [this]
      simp only [had_had]
      by_cases hx : p''.1 = p.1
      · rw [if_pos (Prod.ext hx hs)]; simp [hx]
      · rw [if_neg (fun h => hx (congrArg Prod.fst h))]
        obtain ⟨j, hj⟩ : ∃ j, p''.1 j ≠ p.1 j := by
          by_contra hc; push_neg at hc; exact hx (funext hc)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · simp only [hs, if_false, Finset.sum_const_zero]
      rw [if_neg (fun h => hs (congrArg Prod.snd h))]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma HAA_conjT : (HAA (m := m)).conjTranspose = HAA (m := m) := by
  ext p' p
  simp only [Matrix.conjTranspose_apply, HAA, Matrix.of_apply]
  by_cases hs : p.2 = p'.2
  · rw [if_pos hs, if_pos hs.symm, star_prod]
    apply Finset.prod_congr rfl
    intro j _
    cases hp : p.1 j <;> cases hq : p'.1 j <;> simp [hadamard, Complex.conj_ofReal]
  · rw [if_neg hs, if_neg (Ne.symm hs), star_zero]

end intertw

end L3

namespace L3

section mpart

variable {m l : ℕ}

lemma pdp_apply (G F : Qubits (1 + aT m l) → Qubits (1 + aT m l)) (d : Qubits (1 + aT m l) → ℂ)
    (y z : Qubits (1 + aT m l)) :
    (permMat G * (Matrix.diagonal d * permMat F)) y z = if y = G (F z) then d (F z) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (F z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma rg_lc_unitary (ls : List (List (RG (1 + aT m l)))) (h : ∀ gs ∈ ls, LayerOK gs) :
    (convLC (mkLC ls)).unitary = permMat (evalL ls) := by
  rw [convLC_unitary, mkLC_unitary ls h]

variable (hml : m ≤ 2 ^ l)

/-- `L† · SELECT · L` and its adjoint variant -/
noncomputable def cM (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) :
    LayeredCircuit gqncGateSet (1 + aT m l) :=
  convLC (mkLC (LL hml M₀ M₁ M₂)) ++ sel ++ convLC (mkLC (LL hml M₀ M₁ M₂).reverse)

lemma cM_unitary (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l))
    (d : Qubits (1 + aT m l) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    (cM hml M₀ M₁ M₂ sel).unitary =
      permMat (evalL (LL hml M₀ M₁ M₂).reverse) * (Matrix.diagonal d * permMat (evalL (LL hml M₀ M₁ M₂))) := by
  unfold cM
  rw [lc_unitary_append, lc_unitary_append, hsel, rg_lc_unitary _ (LL_ok hml M₀ M₁ M₂),
    rg_lc_unitary _ (fun gs hgs => LL_ok hml M₀ M₁ M₂ gs (List.mem_reverse.mp hgs))]

lemma cM_intertw (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (sel : LayeredCircuit gqncGateSet (1 + aT m l))
    (d : Qubits (1 + aT m l) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    UE (cM hml M₀ M₁ M₂ sel).unitary = EB (l := l) (Matrix.diagonal fun p =>
      d (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))) := by
  apply intertw_diag
  intro y p
  rw [cM_unitary hml M₀ M₁ M₂ sel d hsel, pdp_apply]
  have hF : evalL (LL hml M₀ M₁ M₂) (emb (l := l) p) =
      asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1) :=
    LL_act hml M₀ M₁ M₂ h₀ h₁ h₂ p.1 p.2
  have hG : evalL (LL hml M₀ M₁ M₂).reverse (evalL (LL hml M₀ M₁ M₂) (emb (l := l) p)) = emb p :=
    evalL_reverse _ (LL_ok hml M₀ M₁ M₂) _
  rw [hG, hF]

/-- the reflection circuit: comparator `3` with threshold `1`, a `Z`, and the comparator again -/
noncomputable def ZL : Layer gqncGateSet (1 + aT m l) := mkLayerQ [mk1 pauliZ memZ (outK 3)]

noncomputable def cR : LayeredCircuit gqncGateSet (1 + aT m l) :=
  convLC (mkLC (CMP m l hml 3 1)) ++ [ZL] ++ convLC (mkLC (CMP m l hml 3 1))

lemma ZL_unitary : LayeredCircuit.unitary [ZL (m := m) (l := l)] =
    Matrix.diagonal (fun z => phZ (z (outK 3))) := by
  rw [single_layer_unitary, ZL, mkLayerQ_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  exact embZ _

lemma thresh_one (x : Qubits m) : thresh m 1 x = decide (x = fun _ => false) := by
  unfold thresh
  congr 1
  apply propext
  rw [Nat.lt_one_iff]
  unfold intVal
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext j
    have := h j (Finset.mem_univ j)
    by_contra hj
    have hj' : x j = true := by simpa using hj
    rw [if_pos hj'] at this
    exact absurd this (by positivity)
  · intro h j _
    rw [h]; simp

lemma cR_intertw (hl : 1 < 2 ^ (2 ^ l)) :
    UE (cR (m := m) (l := l) hml).unitary =
      EB (l := l) (Matrix.diagonal fun p => if p.1 = (fun _ => false) then -1 else 1) := by
  apply intertw_diag
  intro y p
  unfold cR
  rw [lc_unitary_append, lc_unitary_append, ZL_unitary, rg_lc_unitary _ (CMP_ok m l hml 3 1),
    ← Matrix.mul_assoc, Matrix.mul_assoc, pdp_apply]
  have h1 := CMP_act hml 3 1 hl p.2 (vC p.1) (fun q => rfl)
  have hv : vC (l := l) p.1 (Sum.inr (Sum.inr (3, Sum.inl ()))) = false := rfl
  rw [hv, Bool.false_xor] at h1
  have h2 : evalL (CMP m l hml 3 1) (asmT m l p.2 (Function.update (vC (l := l) p.1)
      (Sum.inr (Sum.inr (3, Sum.inl ()))) (thresh m 1 fun j => vC (l := l) p.1 (Sum.inl j)))) =
      asmT m l p.2 (vC p.1) := by
    rw [CMP_act hml 3 1 hl p.2 _ (fun q => by simp [Function.update_apply, vC])]
    congr 1
    funext q
    by_cases hq : q = Sum.inr (Sum.inr (3, Sum.inl ()))
    · subst hq
      simp [Function.update_apply, vC]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
  have hx : (fun j => vC (l := l) p.1 (Sum.inl j)) = p.1 := rfl
  show (if y = evalL (CMP m l hml 3 1) (evalL (CMP m l hml 3 1) (emb p)) then
      phZ (evalL (CMP m l hml 3 1) (emb p) (outK 3)) else 0) = _
  have he : emb (l := l) p = asmT m l p.2 (vC p.1) := rfl
  rw [he, h1, h2, outK, asmT_anc, Function.update_self, hx, thresh_one]
  by_cases h0 : p.1 = fun _ => false
  · simp [h0, phZ]
  · simp [h0, phZ]

end mpart

end L3

namespace L3

section assembly

variable {m l : ℕ}

noncomputable def HAL : Layer gqncGateSet (1 + aT m l) :=
  mkLayerQ ((addrList (m := m) (l := l)).map (fun w => mk1 hadamard memH w))

lemma HAL_pw : ((addrList (m := m) (l := l)).map (fun w => mk1 hadamard memH w)).Pairwise
    (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) := by
  rw [List.pairwise_map]
  refine (addrList_nodup (m := m) (l := l)).imp ?_
  intro a b hab
  rw [mk1_range, mk1_range, Set.disjoint_singleton]
  exact hab

lemma cH_intertw : UE (LayeredCircuit.unitary [HAL (m := m) (l := l)]) = EB (l := l) HAA := by
  rw [single_layer_unitary, HAL, mkLayerQ_gates _ HAL_pw, hadLayer_unitary _ addrList_nodup]
  exact HA_intertw

variable (hml : m ≤ 2 ^ l)

/-- `W_z` with a given `SELECT` segment -/
noncomputable def cW (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) :
    LayeredCircuit gqncGateSet (1 + aT m l) :=
  [HAL] ++ cM hml M₀ M₁ M₂ sel ++ [HAL]

lemma cW_intertw (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (sel : LayeredCircuit gqncGateSet (1 + aT m l))
    (d : Qubits (1 + aT m l) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    UE (cW hml M₀ M₁ M₂ sel).unitary = EB (l := l) (HAA * (Matrix.diagonal (fun p =>
      d (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))) * HAA)) := by
  unfold cW
  rw [lc_unitary_append, lc_unitary_append]
  exact UE_mul _ _ _ _ cH_intertw (UE_mul _ _ _ _ (cM_intertw hml M₀ M₁ M₂ h₀ h₁ h₂ sel d hsel) cH_intertw)

/-- the whole circuit `W_z R W_z† R W_z` -/
noncomputable def cC (M₀ M₁ M₂ : ℕ) : LayeredCircuit gqncGateSet (1 + aT m l) :=
  cW hml M₀ M₁ M₂ [SEL1, SEL2, SEL3] ++ cR hml ++ cW hml M₀ M₁ M₂ [SEL3, SEL2, SEL1d] ++ cR hml ++
    cW hml M₀ M₁ M₂ [SEL1, SEL2, SEL3]

/-- the phase of `SELECT` on the computed state -/
noncomputable def phA (M₀ M₁ M₂ : ℕ) (p : Qubits m × Bool) : ℂ :=
  selPh (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))

noncomputable def phAd (M₀ M₁ M₂ : ℕ) (p : Qubits m × Bool) : ℂ :=
  selPhd (asmT m l p.2 (vL (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))

noncomputable def RA : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 = (fun _ => false) then -1 else 1

lemma cC_intertw (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (hl : 1 < 2 ^ (2 ^ l)) :
    UE (cC hml M₀ M₁ M₂).unitary = EB (l := l)
      ((HAA * (Matrix.diagonal (phA (l := l) M₀ M₁ M₂) * HAA)) * (RA * ((HAA * (Matrix.diagonal (phAd (l := l) M₀ M₁ M₂) * HAA)) *
        (RA * (HAA * (Matrix.diagonal (phA (l := l) M₀ M₁ M₂) * HAA)))))) := by
  unfold cC
  rw [lc_unitary_append, lc_unitary_append, lc_unitary_append, lc_unitary_append]
  have hW := cW_intertw hml M₀ M₁ M₂ h₀ h₁ h₂ _ _ sel_unitary
  have hWd := cW_intertw hml M₀ M₁ M₂ h₀ h₁ h₂ _ _ seld_unitary
  have hR := cR_intertw (m := m) (l := l) hml hl
  exact UE_mul _ _ _ _ hW (UE_mul _ _ _ _ hR (UE_mul _ _ _ _ hWd (UE_mul _ _ _ _ hR hW)))

end assembly

end L3

namespace L3

section alg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sandwich_unitary (A : Matrix ι ι ℂ) (d : ι → ℂ) (hA : A * A = 1) (hAh : A.conjTranspose = A)
    (hd : ∀ i, star (d i) * d i = 1) : A * (Matrix.diagonal d * A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs : star (A * (Matrix.diagonal d * A)) = A * (Matrix.diagonal (fun i => star (d i)) * A) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [hs]
  calc A * (Matrix.diagonal d * A) * (A * (Matrix.diagonal (fun i => star (d i)) * A))
      = A * (Matrix.diagonal d * (A * A) * Matrix.diagonal (fun i => star (d i))) * A := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hA, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * star (d i)) = fun _ => (1 : ℂ) := by
        funext i; rw [mul_comm]; exact hd i
      rw [this, Matrix.diagonal_one, Matrix.mul_one, hA]

lemma sandwich_conjT (A : Matrix ι ι ℂ) (d : ι → ℂ) (hAh : A.conjTranspose = A) :
    (A * (Matrix.diagonal d * A)).conjTranspose = A * (Matrix.diagonal (fun i => star (d i)) * A) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma amp_assoc (W R W' : Matrix ι ι ℂ) : W * (R * (W' * (R * W))) = W * R * W' * R * W := by
  simp only [Matrix.mul_assoc]

end alg

section phases

variable {m l : ℕ}

lemma selPhd_eq (z : Qubits (1 + aT m l)) : selPhd z = star (selPh z) := by
  unfold selPhd selPh
  simp only [star_mul']
  have h1 : ∀ b, star (phZ b) = phZ b := by intro b; cases b <;> simp [phZ]
  have h2 : ∀ b, star (phS b) = phSdg b := by intro b; cases b <;> simp [phS, phSdg]
  have h3 : ∀ b, star (phSdg b) = phS b := by intro b; cases b <;> simp [phS, phSdg]
  have h4 : ∀ p, star (phCZ p) = phCZ p := by intro p; simp only [phCZ]; split_ifs <;> simp
  rw [h1, h2, h3, h4, h4]

lemma selPh_norm (z : Qubits (1 + aT m l)) : star (selPh z) * selPh z = 1 := by
  unfold selPh
  have h1 : ∀ b, star (phZ b) * phZ b = 1 := by intro b; cases b <;> simp [phZ]
  have h2 : ∀ b, star (phS b) * phS b = 1 := by intro b; cases b <;> simp [phS]
  have h3 : ∀ b, star (phSdg b) * phSdg b = 1 := by intro b; cases b <;> simp [phSdg]
  have h4 : ∀ p, star (phCZ p) * phCZ p = 1 := by intro p; simp only [phCZ]; split_ifs <;> simp
  simp only [star_mul']
  calc _ = (star (phZ (z (indW 1))) * phZ (z (indW 1))) * (star (phSdg (z (indW 2))) * phSdg (z (indW 2))) *
      (star (phS (z (indW 3))) * phS (z (indW 3))) *
      (star (phCZ (z (indW 2), z (sysW m l))) * phCZ (z (indW 2), z (sysW m l))) *
      (star (phCZ (z (indW 3), z (sysW m l))) * phCZ (z (indW 3), z (sysW m l))) := by ring
    _ = 1 := by rw [h1, h2, h3, h4, h4]; ring

lemma reflR_eq : reflR (Sy := Bool) (fun _ : Fin m => false) = RA (m := m) := by
  refine Matrix.ext fun p' p => ?_
  simp only [reflR, proj, V0, RA, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul]
  rcases p' with ⟨x', s'⟩
  rcases p with ⟨x, s⟩
  simp only [Prod.mk.injEq, Fintype.sum_bool]
  by_cases hx : x = fun _ => false
  · by_cases hx' : x' = fun _ => false
    · subst hx hx'
      cases s <;> cases s' <;> simp <;> norm_num
    · cases s <;> cases s' <;> simp [hx, hx'] <;> norm_num
  · cases s <;> cases s' <;> simp [hx] <;> (try norm_num) <;> (try (intro h; exact absurd h.symm hx)) <;>
      (split_ifs <;> simp_all)

lemma block_apply' (W : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (s' s : Bool) :
    block (fun _ : Fin m => false) W s' s = W ((fun _ => false), s') ((fun _ => false), s) := by
  simp only [block, V0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((fun _ => false), s)]
  · rw [Finset.sum_eq_single ((fun _ => false), s')]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Prod.ext h.1 h.2))]; simp
    · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Prod.ext h.1 h.2))]; simp
  · simp

lemma had_false (b : Bool) : hadamard false b = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [hadamard]
lemma had_false' (b : Bool) : hadamard b false = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [hadamard]

lemma WA_block (φ : Qubits m × Bool → ℂ) :
    block (fun _ : Fin m => false) (HAA (m := m) * (Matrix.diagonal φ * HAA (m := m))) =
      Matrix.diagonal (fun s => (1 / 2 ^ m : ℂ) * ∑ x, φ (x, s)) := by
  refine Matrix.ext fun s' s => ?_
  rw [block_apply', Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, HAA, Matrix.of_apply, Fintype.sum_prod_type, had_false, had_false',
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.diagonal_apply]
  have hr : (((Real.sqrt 2)⁻¹ : ℂ) ^ m) * (((Real.sqrt 2)⁻¹ : ℂ) ^ m) = 1 / 2 ^ m := by
    rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rw [inv_pow, one_div]
  have key : ∀ x : Qubits m, ∑ σ : Bool, (if s' = σ then ((Real.sqrt 2)⁻¹ : ℂ) ^ m else 0) *
      (φ (x, σ) * (if σ = s then ((Real.sqrt 2)⁻¹ : ℂ) ^ m else 0)) =
      if s' = s then (1 / 2 ^ m : ℂ) * φ (x, s) else 0 := by
    intro x
    rw [Fintype.sum_bool]
    cases s' <;> cases s <;> simp <;> linear_combination (φ _) * hr
  simp only [key]
  split_ifs with hss
  · subst hss; rw [Finset.mul_sum]
  · simp

end phases

end L3

namespace L3

section count

variable {m l : ℕ}

/-- the address value as an equivalence -/
noncomputable def eInt (m : ℕ) : Qubits m ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma eInt_val (x : Qubits m) : ((eInt m x : Fin (2 ^ m)) : ℕ) = intVal x := by
  unfold eInt intVal
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm, id]
  have hf : finTwoEquiv.symm false = 0 := by rw [Equiv.symm_apply_eq]; rfl
  have ht : finTwoEquiv.symm true = 1 := by rw [Equiv.symm_apply_eq]; rfl
  cases x i <;> simp [hf, ht]

lemma sum_intVal (g : ℕ → ℂ) : ∑ x : Qubits m, g (intVal x) = ∑ v ∈ Finset.range (2 ^ m), g v := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (eInt m).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [eInt_val]

/-- the phase as a function of the address value -/
noncomputable def ph4 (M₀ M₁ M₂ : ℕ) (v : ℕ) (s : Bool) : ℂ :=
  if v < M₀ then 1 else if v < M₁ then -1 else
    if v < M₂ then -Complex.I * (if s then -1 else 1) else Complex.I * (if s then -1 else 1)

lemma phA_eq (M₀ M₁ M₂ : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (p : Qubits m × Bool) :
    phA (l := l) M₀ M₁ M₂ p = ph4 M₀ M₁ M₂ (intVal p.1) p.2 := by
  unfold phA selPh ph4
  simp only [indW, asmT_anc, asmT_sys, vL, thresh]
  simp only [Fin.isValue, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide, if_false, if_true]
  set v := intVal p.1
  by_cases h0 : v < M₀
  · have h1 : v < M₁ := by omega
    have h2 : v < M₂ := by omega
    simp [h0, h1, h2, phZ, phS, phSdg, phCZ]
  · by_cases h1 : v < M₁
    · have h2 : v < M₂ := by omega
      simp [h0, h1, h2, phZ, phS, phSdg, phCZ]
    · by_cases h2 : v < M₂
      · cases p.2 <;> simp [h0, h1, h2, phZ, phS, phSdg, phCZ]
      · cases p.2 <;> simp [h0, h1, h2, phZ, phS, phSdg, phCZ]

lemma sum_const_Ico (a b : ℕ) (c : ℂ) (f : ℕ → ℂ) (hf : ∀ v, a ≤ v → v < b → f v = c) :
    ∑ v ∈ Finset.Ico a b, f v = (b - a : ℕ) * c := by
  rw [Finset.sum_congr rfl (fun v hv => hf v (Finset.mem_Ico.mp hv).1 (Finset.mem_Ico.mp hv).2)]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

lemma sum_ph4 (M₀ M₁ M₂ N : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (h2N : M₂ ≤ N) (s : Bool) :
    ∑ v ∈ Finset.range N, ph4 M₀ M₁ M₂ v s =
      (M₀ : ℂ) - ((M₁ - M₀ : ℕ) : ℂ) + ((M₂ - M₁ : ℕ) : ℂ) * (-Complex.I * (if s then -1 else 1)) +
        ((N - M₂ : ℕ) : ℂ) * (Complex.I * (if s then -1 else 1)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (le_trans h01 (le_trans h12 h2N)),
    ← Finset.sum_Ico_consecutive _ h01 (le_trans h12 h2N), ← Finset.sum_Ico_consecutive _ h12 h2N]
  have e0 : ∑ v ∈ Finset.range M₀, ph4 M₀ M₁ M₂ v s = (M₀ : ℂ) := by
    rw [Finset.sum_congr rfl (fun v hv => show ph4 M₀ M₁ M₂ v s = 1 by
      unfold ph4; rw [if_pos (Finset.mem_range.mp hv)])]
    simp
  rw [e0, sum_const_Ico M₀ M₁ (-1) _ (fun v h1 h2 => by unfold ph4; rw [if_neg (by omega), if_pos h2]),
    sum_const_Ico M₁ M₂ _ _ (fun v h1 h2 => by unfold ph4; rw [if_neg (by omega), if_neg (by omega), if_pos h2]),
    sum_const_Ico M₂ N _ _ (fun v h1 h2 => by
      unfold ph4; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
  ring

end count

end L3

namespace L3

section vec

open scoped Matrix

variable {m l : ℕ}

lemma Emat_mulVec_emb (u : Qubits m × Bool → ℂ) (p : Qubits m × Bool) :
    (Emat (m := m) (l := l) *ᵥ u) (emb p) = u p := by
  simp only [Matrix.mulVec, dotProduct, Emat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (emb_inj h).symm)]
  · simp

lemma Emat_mulVec_off (u : Qubits m × Bool → ℂ) (y : Qubits (1 + aT m l)) (hy : ∀ p, y ≠ emb p) :
    (Emat (m := m) (l := l) *ᵥ u) y = 0 := by
  simp only [Matrix.mulVec, dotProduct, Emat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  apply Finset.sum_eq_zero
  intro p _
  rw [if_neg (hy p)]

lemma Emat_norm (u : Qubits m × Bool → ℂ) :
    ‖(WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ u) : EuclideanSpace ℂ (Qubits (1 + aT m l)))‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Qubits m × Bool))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h1 : ∑ y : Qubits (1 + aT m l), ‖(Emat (m := m) (l := l) *ᵥ u) y‖ ^ 2 =
      ∑ y ∈ Finset.univ.image (emb (m := m) (l := l)), ‖(Emat (m := m) (l := l) *ᵥ u) y‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have : ∀ p, y ≠ emb p := by
      intro p hp; apply hy; rw [hp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    rw [Emat_mulVec_off u y this]; simp
  simp only [WithLp.ofLp_toLp] at *
  rw [h1, Finset.sum_image (fun a _ b _ h => emb_inj h)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Emat_mulVec_emb]

/-- a one-qubit vector as a `Bool`-indexed vector -/
noncomputable def toB (ψ : EuclideanSpace ℂ (Qubits 1)) : Bool → ℂ := fun b => ψ (fun _ => b)

lemma qubits1_eq (z : Qubits 1) : z = fun _ => z 0 := by
  funext i; rw [Subsingleton.elim i 0]

lemma toB_norm (ψ : EuclideanSpace ℂ (Qubits 1)) :
    ‖(WithLp.toLp 2 (toB ψ) : EuclideanSpace ℂ Bool)‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [WithLp.ofLp_toLp, toB]
  let e : Bool ≃ Qubits 1 := ⟨fun b => fun _ => b, fun z => z 0, fun b => rfl,
    fun z => (qubits1_eq z).symm⟩
  exact (e.sum_comp (fun z => ‖ψ z‖ ^ 2))

lemma zav_eq (ψ : EuclideanSpace ℂ (Qubits 1)) :
    zeroAncillaVec ψ (aT m l) =
      WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ)) := by
  unfold zeroAncillaVec
  congr 1
  funext z
  by_cases h : (qubitsAppendEquiv 1 (aT m l) z).2 = fun _ => false
  · rw [if_pos h]
    have hz : z = emb ((fun _ => false), z (sysW m l)) := by
      apply stateT_eq
      · simp [emb, asmT_sys]
      · intro q
        have := congrFun h (eT m l q)
        simp only [qubitsAppendEquiv, Equiv.coe_fn_mk] at this
        rcases q with j | q
        · simpa [emb, asmT_anc, vC, ancT] using this
        · simpa [emb, asmT_anc, vC, ancT] using this
    rw [hz, Emat_mulVec_emb]
    simp only [Matrix.mulVec, dotProduct, V0, Matrix.of_apply, true_and, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, toB]
    rw [← hz]
    have h1 : (qubitsAppendEquiv 1 (aT m l) z).1 = fun _ => z (sysW m l) := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [qubitsAppendEquiv, sysW]
    rw [h1]
  · rw [if_neg h]
    by_cases h2 : ∃ p, z = emb (l := l) p
    · obtain ⟨p, rfl⟩ := h2
      rw [Emat_mulVec_emb]
      simp only [Matrix.mulVec, dotProduct, V0, Matrix.of_apply]
      symm
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg]; · simp
      rintro ⟨h1, -⟩
      apply h
      funext k
      simp only [qubitsAppendEquiv, Equiv.coe_fn_mk]
      have : (Fin.natAdd 1 k : Fin (1 + aT m l)) = ancT m l ((eT m l).symm k) := by simp [ancT]
      rw [this]
      rcases hq : (eT m l).symm k with j | q
      · simp [emb, asmT_anc, vC, h1]
      · simp [emb, asmT_anc, vC]
    · rw [Emat_mulVec_off _ _ (fun p hp => h2 ⟨p, hp⟩)]

lemma toB_act (U : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ (Qubits 1)) :
    toB (act (U.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) ψ) = U *ᵥ toB ψ := by
  funext b
  simp only [toB, act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  let e : Bool ≃ Qubits 1 := ⟨fun b => fun _ => b, fun z => z 0, fun b => rfl,
    fun z => (qubits1_eq z).symm⟩
  exact (e.sum_comp (fun z => U b (z 0) * ψ z)).symm

end vec

end L3

namespace L3

section core

open scoped Matrix

variable {m l : ℕ}

lemma sum_phA (M₀ M₁ M₂ : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (h2N : M₂ ≤ 2 ^ m) (s : Bool) :
    ∑ x : Qubits m, phA (l := l) M₀ M₁ M₂ (x, s) =
      (M₀ : ℂ) - ((M₁ - M₀ : ℕ) : ℂ) + ((M₂ - M₁ : ℕ) : ℂ) * (-Complex.I * (if s then -1 else 1)) +
        ((2 ^ m - M₂ : ℕ) : ℂ) * (Complex.I * (if s then -1 else 1)) := by
  have : ∀ x : Qubits m, phA (l := l) M₀ M₁ M₂ (x, s) = ph4 M₀ M₁ M₂ (intVal x) s :=
    fun x => phA_eq M₀ M₁ M₂ h01 h12 (x, s)
  simp only [this]
  rw [sum_intVal (fun v => ph4 M₀ M₁ M₂ v s), sum_ph4 M₀ M₁ M₂ _ h01 h12 h2N]

theorem core (θ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 8) (hml1 : m + 1 ≤ 2 ^ l) (n : Fin 4 → ℕ)
    (hn : ∑ j, n j = 2 ^ m)
    (hz : ‖(((n 0 : ℂ) - n 1) + Complex.I * ((n 2 : ℂ) - n 3)) / 2 ^ m
          - Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) / 2‖ ≤ δ) :
    CleanlyApproxWith (cC (m := m) (l := l) (by omega) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary
      (rzQ θ) (-1) (5 * δ) := by
  have hml : m ≤ 2 ^ l := by omega
  have hsum : n 0 + n 1 + n 2 + n 3 = 2 ^ m := by
    rw [← hn, Fin.sum_univ_four]
  have h01 : n 0 ≤ n 0 + n 1 := by omega
  have h12 : n 0 + n 1 ≤ n 0 + n 1 + n 2 := by omega
  have h2N : n 0 + n 1 + n 2 ≤ 2 ^ m := by omega
  have hbig : 2 ^ m < 2 ^ (2 ^ l) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hM0 : n 0 < 2 ^ (2 ^ l) := by omega
  have hM1 : n 0 + n 1 < 2 ^ (2 ^ l) := by omega
  have hM2 : n 0 + n 1 + n 2 < 2 ^ (2 ^ l) := by omega
  have hl : 1 < 2 ^ (2 ^ l) := Nat.one_lt_two_pow (by positivity)
  have hI := cC_intertw hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) hM0 hM1 hM2 hl
  -- the amplified operator
  set φ := phA (l := l) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) with hφ
  have hφd : phAd (l := l) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) = fun p => star (φ p) := by
    funext p; simp only [phAd, hφ, phA, selPhd_eq]
  set W := HAA (m := m) * (Matrix.diagonal φ * HAA (m := m)) with hWdef
  have hWd : HAA (m := m) * (Matrix.diagonal (phAd (l := l) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)) * HAA (m := m)) =
      W.conjTranspose := by
    rw [hφd, hWdef, sandwich_conjT _ _ HAA_conjT]
  have hamp : W * (RA * (W.conjTranspose * (RA * W))) = amp (fun _ : Fin m => false) W := by
    rw [amp_assoc, ← reflR_eq]; rfl
  rw [hWd, hamp] at hI
  have hWu : W ∈ Matrix.unitaryGroup (Qubits m × Bool) ℂ :=
    sandwich_unitary _ _ HAA_mul_self HAA_conjT (fun p => selPh_norm _)
  set z : ℂ := (((n 0 : ℂ) - n 1) + Complex.I * ((n 2 : ℂ) - n 3)) / 2 ^ m with hzdef
  have hB : block (fun _ : Fin m => false) W = Matrix.diagonal fun b => if b then z else (starRingEnd ℂ) z := by
    rw [hWdef, WA_block]
    congr 1
    funext s
    rw [sum_phA _ _ _ h01 h12 h2N]
    have e1 : ((n 0 + n 1 - n 0 : ℕ) : ℂ) = n 1 := by rw [Nat.add_sub_cancel_left]
    have e2 : ((n 0 + n 1 + n 2 - (n 0 + n 1) : ℕ) : ℂ) = n 2 := by rw [Nat.add_sub_cancel_left]
    have e3 : ((2 ^ m - (n 0 + n 1 + n 2) : ℕ) : ℂ) = n 3 := by
      rw [show 2 ^ m - (n 0 + n 1 + n 2) = n 3 by omega]
    rw [e1, e2, e3]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
    cases s
    · simp only [Bool.false_eq_true, if_false, hzdef, map_div₀, map_add, map_sub, map_mul,
        Complex.conj_I, map_natCast, map_pow, map_ofNat]
      field_simp
      ring
    · simp only [if_true, hzdef]
      field_simp
      ring
  obtain ⟨-, hop, h5, -⟩ := lemma_5 (fun _ : Fin m => false) θ δ hδ0 hδ1 W hWu z hB hz
  -- the vector estimate
  intro ψ
  rw [zav_eq, zav_eq, rzQ, toB_act]
  have hact : act (cC (m := m) (l := l) hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary
      (WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ))) =
      WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (amp (fun _ : Fin m => false) W *ᵥ
        (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ))) := by
    unfold act
    congr 1
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have : (cC (m := m) (l := l) hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary * Emat (m := m) (l := l) =
        Emat (m := m) (l := l) * amp (fun _ : Fin m => false) W := hI
    rw [this]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hact]
  have hcomb : (WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (amp (fun _ : Fin m => false) W *ᵥ
        (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toB ψ))) : EuclideanSpace ℂ (Qubits (1 + aT m l))) -
      (-1 : ℂ) • (WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ
        (ShendeQSD.Synthesis.rz θ *ᵥ toB ψ)))) =
      WithLp.toLp 2 (Emat (m := m) (l := l) *ᵥ ((amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) *ᵥ toB ψ)) := by
    rw [neg_one_smul, sub_neg_eq_add, ← WithLp.toLp_add]
    congr 1
    rw [Matrix.add_mulVec, Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomb, Emat_norm]
  have hle := Matrix.l2_opNorm_mulVec (amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) (WithLp.toLp 2 (toB ψ))
  have hn' : ‖(WithLp.toLp 2 (toB ψ) : EuclideanSpace ℂ Bool)‖ = ‖ψ‖ := toB_norm ψ
  calc ‖(WithLp.toLp 2 ((amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) *ᵥ toB ψ) :
          EuclideanSpace ℂ (Qubits m × Bool))‖
      ≤ specNorm (amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) * ‖ψ‖ := by
        rw [← hn']; exact hle
    _ ≤ (Real.sqrt 13 * δ) * ‖ψ‖ := by gcongr
    _ ≤ 5 * δ * ‖ψ‖ := by gcongr

end core

end L3

namespace L3

section resources

variable {m l : ℕ} (hml : m ≤ 2 ^ l)

lemma TOT_lsum (M : ℕ) : ((TOT m l M hml).map List.length).sum ≤ 4 * m + 8 * 2 ^ l + 1 := by
  simp only [TOT, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := FWD_size m l M hml
  simp only [OUTL, List.length_singleton]
  omega

lemma TOT_len (M : ℕ) : (TOT m l M hml).length = 4 * l + 7 := by
  simp [TOT, FWD_length]; ring

lemma rgc_depth (ls : List (List (RG (1 + aT m l)))) : (convLC (mkLC ls)).depth = ls.length := by
  rw [convLC_depth, mkLC_depth]

lemma rgc_size (ls : List (List (RG (1 + aT m l)))) : (convLC (mkLC ls)).size ≤ (ls.map List.length).sum := by
  rw [convLC_size]; exact mkLC_size ls

lemma CMP_len (k : Fin 4) (M : ℕ) : (CMP m l hml k M).length = 4 * l + 7 := by
  rw [CMP, mapL_length, TOT_len]

lemma CMP_lsum (k : Fin 4) (M : ℕ) : ((CMP m l hml k M).map List.length).sum ≤ 4 * m + 8 * 2 ^ l + 1 := by
  rw [CMP, mapL_size]; exact TOT_lsum hml M

lemma LL_len (M₀ M₁ M₂ : ℕ) : (LL hml M₀ M₁ M₂).length = 12 * l + 23 := by
  simp only [LL, List.length_append, CMP_len, List.length_cons, List.length_nil]; ring

lemma LL_lsum (M₀ M₁ M₂ : ℕ) : ((LL hml M₀ M₁ M₂).map List.length).sum ≤ 3 * (4 * m + 8 * 2 ^ l + 1) + 7 := by
  simp only [LL, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 := CMP_lsum hml 0 M₀
  have h1 := CMP_lsum hml 1 M₁
  have h2 := CMP_lsum hml 2 M₂
  have : (IND1 (m := m) (l := l)).length = 4 := rfl
  have : (IND2 (m := m) (l := l)).length = 3 := rfl
  omega

lemma depth_single (L : Layer gqncGateSet (1 + aT m l)) : LayeredCircuit.depth [L] = 1 := rfl
lemma size_single (L : Layer gqncGateSet (1 + aT m l)) : LayeredCircuit.size [L] = L.gates.length := by
  simp [LayeredCircuit.size]

lemma HAL_len : (HAL (m := m) (l := l)).gates.length = m := by
  rw [HAL, mkLayerQ_gates _ HAL_pw]; simp [addrList]

lemma sel_depth : LayeredCircuit.depth [SEL1 (m := m) (l := l), SEL2, SEL3] = 3 := rfl
lemma seld_depth : LayeredCircuit.depth [SEL3 (m := m) (l := l), SEL2, SEL1d] = 3 := rfl

lemma sel_size : LayeredCircuit.size [SEL1 (m := m) (l := l), SEL2, SEL3] ≤ 5 := by
  simp only [LayeredCircuit.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : (SEL1 (m := m) (l := l)).gates.length ≤ 3 := by
    unfold SEL1 mkLayerQ; split_ifs <;> simp
  have h2 : (SEL2 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL2 mkLayerQ; split_ifs <;> simp
  have h3 : (SEL3 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL3 mkLayerQ; split_ifs <;> simp
  omega

lemma seld_size : LayeredCircuit.size [SEL3 (m := m) (l := l), SEL2, SEL1d] ≤ 5 := by
  simp only [LayeredCircuit.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : (SEL1d (m := m) (l := l)).gates.length ≤ 3 := by
    unfold SEL1d mkLayerQ; split_ifs <;> simp
  have h2 : (SEL2 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL2 mkLayerQ; split_ifs <;> simp
  have h3 : (SEL3 (m := m) (l := l)).gates.length ≤ 1 := by
    unfold SEL3 mkLayerQ; split_ifs <;> simp
  omega

lemma ZL_size : (ZL (m := m) (l := l)).gates.length ≤ 1 := by
  unfold ZL mkLayerQ; split_ifs <;> simp

lemma cW_depth (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) (hs : sel.depth = 3) :
    (cW hml M₀ M₁ M₂ sel).depth = 24 * l + 51 := by
  simp only [cW, cM, lc_depth_append, depth_single, rgc_depth, List.length_reverse, LL_len, hs]
  ring

lemma cW_size (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit gqncGateSet (1 + aT m l)) (hs : sel.size ≤ 5) :
    (cW hml M₀ M₁ M₂ sel).size ≤ 2 * m + 2 * (3 * (4 * m + 8 * 2 ^ l + 1) + 7) + 5 := by
  simp only [cW, cM, lc_size_append, size_single, HAL_len]
  have h1 := rgc_size (LL hml M₀ M₁ M₂)
  have h2 := rgc_size (LL hml M₀ M₁ M₂).reverse
  rw [List.map_reverse, List.sum_reverse] at h2
  have h3 := LL_lsum hml M₀ M₁ M₂
  omega

lemma cR_depth : (cR (m := m) (l := l) hml).depth = 8 * l + 15 := by
  simp only [cR, lc_depth_append, depth_single, rgc_depth, CMP_len]
  ring

lemma cR_size : (cR (m := m) (l := l) hml).size ≤ 2 * (4 * m + 8 * 2 ^ l + 1) + 1 := by
  simp only [cR, lc_size_append, size_single]
  have h1 := rgc_size (CMP m l hml 3 1)
  have h2 := CMP_lsum hml 3 1
  have h3 := ZL_size (m := m) (l := l)
  omega

lemma cC_depth (M₀ M₁ M₂ : ℕ) : (cC hml M₀ M₁ M₂).depth = 88 * l + 183 := by
  simp only [cC, lc_depth_append, cW_depth hml M₀ M₁ M₂ _ sel_depth, cW_depth hml M₀ M₁ M₂ _ seld_depth,
    cR_depth]
  ring

lemma cC_size (M₀ M₁ M₂ : ℕ) : (cC hml M₀ M₁ M₂).size ≤ 94 * m + 176 * 2 ^ l + 81 := by
  simp only [cC, lc_size_append]
  have h1 := cW_size hml M₀ M₁ M₂ _ sel_size
  have h2 := cW_size hml M₀ M₁ M₂ _ seld_size
  have h3 := cR_size (m := m) (l := l) hml
  omega

lemma aT_le : aT m l ≤ m + 8 + 16 * 2 ^ l := by
  have hn := card_node (l := l)
  simp only [aT, AncT, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Anc,
    Fintype.card_bool]
  nlinarith

end resources

end L3

namespace L3

/-! ## Wide classical gates: targets ⊕= AND(controls) -/

lemma all_congr_mem' {α : Type} (l : List α) (p q : α → Bool) (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

inductive CG (n : ℕ) where
  | x (t : Fin n)
  | cx (c t : Fin n)
  | fo (c : Fin n) (ts : List (Fin n))
  | gt (cs : List (Fin n)) (t : Fin n)

namespace CG

variable {n : ℕ}

def cs : CG n → List (Fin n)
  | x _ => []
  | cx c _ => [c]
  | fo c _ => [c]
  | gt cs _ => cs

def ts : CG n → List (Fin n)
  | x t => [t]
  | cx _ t => [t]
  | fo _ ts => ts
  | gt _ t => [t]

def fn (g : CG n) (z : Qubits n) : Qubits n :=
  fun w => if w ∈ g.ts then xor (z w) (g.cs.all z) else z w

def wires (g : CG n) : Set (Fin n) := {w | w ∈ g.cs ∨ w ∈ g.ts}

def Valid (wF wT : ℕ) : CG n → Prop
  | x _ => True
  | cx c t => c ≠ t
  | fo c ts => ts.Nodup ∧ c ∉ ts ∧ 1 ≤ ts.length ∧ ts.length ≤ wF
  | gt cs t => cs.Nodup ∧ t ∉ cs ∧ 1 ≤ cs.length ∧ cs.length ≤ wT

lemma cs_ts_disj (wF wT : ℕ) (g : CG n) (hg : g.Valid wF wT) : ∀ w ∈ g.cs, w ∉ g.ts := by
  cases g with
  | x t => simp [cs]
  | cx c t => simp only [CG.cs, CG.ts, List.mem_singleton]; rintro w rfl; exact hg
  | fo c ts => simp only [CG.cs, CG.ts, List.mem_singleton]; rintro w rfl; exact hg.2.1
  | gt cs t => simp only [CG.cs, CG.ts, List.mem_singleton]; intro w hw h; subst h; exact hg.2.1 hw

lemma ts_nodup (wF wT : ℕ) (g : CG n) (hg : g.Valid wF wT) : g.ts.Nodup := by
  cases g with
  | x t => simp [ts]
  | cx c t => simp [ts]
  | fo c ts => exact hg.1
  | gt cs t => simp [CG.ts]

lemma ctrl_congr (g : CG n) (z z' : Qubits n) (h : ∀ w ∈ g.cs, z w = z' w) :
    g.cs.all z = g.cs.all z' :=
  all_congr_mem' _ _ _ h

/-- a generic permutation gate embeds as the permutation of its lift -/
lemma embed_perm {k : ℕ} (F : Qubits k → Qubits k) (w : Fin k ↪ Fin n) (G : Qubits n → Qubits n)
    (hoff : ∀ z a, a ∉ Set.range w → G z a = z a) (hon : ∀ z, G z ∘ w = F (z ∘ w)) :
    embedOp (Matrix.of fun y z => if y = F z then (1 : ℂ) else 0) w = permMat G := by
  ext y z
  simp only [embedOp, permMat, Matrix.of_apply]
  by_cases h : y = G z
  · subst h
    rw [if_pos (fun a ha => hoff z a ha), if_pos (hon z), if_pos rfl]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h
      funext a
      by_cases ha : a ∈ Set.range w
      · obtain ⟨i, rfl⟩ := ha
        have := congrFun h2 i
        have h3 := congrFun (hon z) i
        simp only [Function.comp_apply] at this h3
        rw [this, h3]
      · rw [h1 a ha, hoff z a ha]
    · rfl
    · rfl

lemma embed_perm' {k : ℕ} (F : Qubits k → Qubits k) (f : Fin k → Fin n) (hf : Function.Injective f)
    (G : Qubits n → Qubits n)
    (hoff : ∀ z a, (∀ i, f i ≠ a) → G z a = z a) (hon : ∀ z i, G z (f i) = F (z ∘ f) i) :
    embedOp (Matrix.of fun y z => if y = F z then (1 : ℂ) else 0) ⟨f, hf⟩ = permMat G := by
  apply embed_perm
  · intro z a ha
    exact hoff z a (fun i hi => ha ⟨i, hi⟩)
  · intro z; funext i; exact hon z i

lemma fn_off (g : CG n) (z : Qubits n) (w : Fin n) (hw : w ∉ g.ts) : g.fn z w = z w := by
  simp [fn, hw]

/-! ### gate applications in `G_QACf` -/

variable {wF wT : ℕ}

lemma memX : Gate.ofMatrix1 pauliX ∈ gqacfGateSet wF wT := by simp [gqacfGateSet]
lemma memCX : Gate.ofMatrix2 cnot ∈ gqacfGateSet wF wT := by simp [gqacfGateSet]
lemma memFO (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ wF) : fanOut k ∈ gqacfGateSet wF wT := by
  simp only [gqacfGateSet, Set.mem_union, Set.mem_setOf_eq]
  left; right; exact ⟨k, h1, h2, rfl⟩
lemma memGT (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ wT) : gToffoli k ∈ gqacfGateSet wF wT := by
  simp only [gqacfGateSet, Set.mem_union, Set.mem_setOf_eq]
  right; exact ⟨k, h1, h2, rfl⟩

def appX (t : Fin n) : GateApp (gqacfGateSet wF wT) n :=
  ⟨Gate.ofMatrix1 pauliX, memX, ⟨![t], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

def appCX (c t : Fin n) (h : c ≠ t) : GateApp (gqacfGateSet wF wT) n :=
  ⟨Gate.ofMatrix2 cnot, memCX, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

lemma cons_inj (c : Fin n) (ts : List (Fin n)) (hnd : ts.Nodup) (hc : c ∉ ts) :
    Function.Injective (Fin.cons c (fun i : Fin ts.length => ts.get i) : Fin (ts.length + 1) → Fin n) := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · intro _; rfl
  · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
    exact absurd (h ▸ List.get_mem ts j) hc
  · intro h; simp only [Fin.cons_zero, Fin.cons_succ] at h
    exact absurd (h.symm ▸ List.get_mem ts i) hc
  · intro h; simp only [Fin.cons_succ] at h
    rw [List.Nodup.get_inj_iff hnd] at h
    rw [h]

lemma snoc_inj (cs : List (Fin n)) (t : Fin n) (hnd : cs.Nodup) (ht : t ∉ cs) :
    Function.Injective (Fin.snoc (fun i : Fin cs.length => cs.get i) t : Fin (cs.length + 1) → Fin n) := by
  intro a b
  refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
  · intro _; rfl
  · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd (h ▸ List.get_mem cs j) ht
  · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
    exact absurd (h.symm ▸ List.get_mem cs i) ht
  · intro h; simp only [Fin.snoc_castSucc] at h
    rw [List.Nodup.get_inj_iff hnd] at h
    rw [h]

def appFO (c : Fin n) (ts : List (Fin n)) (h1 : 1 ≤ ts.length) (h2 : ts.length ≤ wF) (hnd : ts.Nodup)
    (hc : c ∉ ts) : GateApp (gqacfGateSet wF wT) n :=
  ⟨fanOut ts.length, memFO _ h1 h2, ⟨_, cons_inj c ts hnd hc⟩⟩

def appGT (cs : List (Fin n)) (t : Fin n) (h1 : 1 ≤ cs.length) (h2 : cs.length ≤ wT) (hnd : cs.Nodup)
    (ht : t ∉ cs) : GateApp (gqacfGateSet wF wT) n :=
  ⟨gToffoli cs.length, memGT _ h1 h2, ⟨_, snoc_inj cs t hnd ht⟩⟩


noncomputable def toApp (g : CG n) : GateApp (gqacfGateSet wF wT) n :=
  match g with
  | x t => appX t
  | cx c t => if h : c ≠ t then appCX c t h else appX t
  | fo c ts => if h : ts.Nodup ∧ c ∉ ts ∧ 1 ≤ ts.length ∧ ts.length ≤ wF then
      appFO c ts h.2.2.1 h.2.2.2 h.1 h.2.1 else appX c
  | gt cs t => if h : cs.Nodup ∧ t ∉ cs ∧ 1 ≤ cs.length ∧ cs.length ≤ wT then
      appGT cs t h.2.2.1 h.2.2.2 h.1 h.2.1 else appX t

lemma toApp_cx (c t : Fin n) (h : c ≠ t) :
    toApp (wF := wF) (wT := wT) (cx c t) = appCX c t h := dif_pos h

lemma toApp_fo (c : Fin n) (ts : List (Fin n)) (h : ts.Nodup ∧ c ∉ ts ∧ 1 ≤ ts.length ∧ ts.length ≤ wF) :
    toApp (wF := wF) (wT := wT) (fo c ts) = appFO c ts h.2.2.1 h.2.2.2 h.1 h.2.1 := dif_pos h

lemma toApp_gt (cs : List (Fin n)) (t : Fin n) (h : cs.Nodup ∧ t ∉ cs ∧ 1 ≤ cs.length ∧ cs.length ≤ wT) :
    toApp (wF := wF) (wT := wT) (gt cs t) = appGT cs t h.2.2.1 h.2.2.2 h.1 h.2.1 := dif_pos h

lemma fn_x (t : Fin n) : (x t).fn = (RG.x t).fn := by
  funext z w
  simp only [fn, ts, cs, List.mem_singleton, List.all_nil, RG.fn, RG.targ, RG.ctrl]
  by_cases h : w = t
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne h]

lemma fn_cx (c t : Fin n) : (cx c t).fn = (RG.cx c t).fn := by
  funext z w
  simp only [fn, ts, cs, List.mem_singleton, List.all_cons, List.all_nil, Bool.and_true, RG.fn,
    RG.targ, RG.ctrl]
  by_cases h : w = t
  · subst h; simp
  · rw [if_neg h, Function.update_of_ne h]

lemma all_get (l : List (Fin n)) (z : Qubits n) :
    l.all z = decide (∀ i : Fin l.length, z (l.get i) = true) := by
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff]
  constructor
  · intro h i; exact h _ (List.get_mem l i)
  · intro h a ha
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    exact h i

lemma embed_toApp' (g : CG n) (hg : g.Valid wF wT) :
    embedOp (toApp (wF := wF) (wT := wT) g).gate.mat (toApp (wF := wF) (wT := wT) g).wires = permMat g.fn := by
  cases g with
  | x t =>
    rw [fn_x]; exact RG.embed_mkX t
  | cx c t =>
    have hg' : c ≠ t := hg
    rw [toApp_cx c t hg', fn_cx]; exact RG.embed_mkCX c t hg'
  | fo c ts =>
    have hg' : ts.Nodup ∧ c ∉ ts ∧ 1 ≤ ts.length ∧ ts.length ≤ wF := hg
    rw [toApp_fo c ts hg']
    show embedOp (fanOutMat ts.length) ⟨Fin.cons c (fun i => ts.get i), _⟩ = permMat (fo c ts).fn
    apply embed_perm' (fun z j => if j = 0 then z 0 else xor (z j) (z 0))
    · intro z a ha
      apply fn_off
      intro hat
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hat
      exact ha i.succ rfl
    · intro z j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cons_zero, if_true, Function.comp_apply]
        exact fn_off _ _ _ hg'.2.1
      · simp only [Fin.cons_succ, Fin.succ_ne_zero, if_false, Function.comp_apply, Fin.cons_zero]
        simp [fn, CG.ts, CG.cs, List.get_mem]
  | gt cs t =>
    have hg' : cs.Nodup ∧ t ∉ cs ∧ 1 ≤ cs.length ∧ cs.length ≤ wT := hg
    rw [toApp_gt cs t hg']
    show embedOp (gToffoliMat cs.length) ⟨Fin.snoc (fun i => cs.get i) t, _⟩ = permMat (gt cs t).fn
    apply embed_perm' (fun z => Function.update z (Fin.last cs.length)
      (xor (z (Fin.last cs.length)) (decide (∀ i : Fin cs.length, z i.castSucc = true))))
    · intro z a ha
      apply fn_off
      intro hat
      simp only [CG.ts, List.mem_singleton] at hat
      subst hat
      exact ha (Fin.last _) (by simp)
    · intro z j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, Function.update_self, Function.comp_apply, Fin.snoc_castSucc]
        simp only [fn, CG.ts, CG.cs, List.mem_singleton, if_true]
        rw [all_get]
      · rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        apply fn_off
        simp only [CG.ts, List.mem_singleton]
        intro h
        exact hg'.2.1 (h ▸ List.get_mem cs i)

lemma range_toApp' (g : CG n) (hg : g.Valid wF wT) :
    Set.range (toApp (wF := wF) (wT := wT) g).wires = g.wires := by
  ext w
  cases g with
  | x t =>
    simp only [toApp, wires, CG.cs, CG.ts, List.not_mem_nil, List.mem_singleton, false_or, Set.mem_setOf_eq]
    exact (Set.ext_iff.mp (RG.range_mkX t) w).trans Set.mem_singleton_iff
  | cx c t =>
    have hg' : c ≠ t := hg
    rw [toApp_cx c t hg']
    simp only [wires, CG.cs, CG.ts, List.mem_singleton, Set.mem_setOf_eq]
    have := Set.ext_iff.mp (RG.range_mkCX c t hg') w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    exact this
  | fo c ts =>
    have hg' : ts.Nodup ∧ c ∉ ts ∧ 1 ≤ ts.length ∧ ts.length ≤ wF := hg
    rw [toApp_fo c ts hg']
    show w ∈ Set.range (Fin.cons c (fun i => ts.get i) : Fin (ts.length + 1) → Fin n) ↔ _
    simp only [wires, CG.cs, CG.ts, List.mem_singleton, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      revert j
      refine Fin.cases ?_ (fun i => ?_)
      · left; rfl
      · right; simp [List.get_mem]
    · rintro (rfl | h)
      · exact ⟨0, rfl⟩
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
        exact ⟨i.succ, rfl⟩
  | gt cs t =>
    have hg' : cs.Nodup ∧ t ∉ cs ∧ 1 ≤ cs.length ∧ cs.length ≤ wT := hg
    rw [toApp_gt cs t hg']
    show w ∈ Set.range (Fin.snoc (fun i => cs.get i) t : Fin (cs.length + 1) → Fin n) ↔ _
    simp only [wires, CG.cs, CG.ts, List.mem_singleton, Set.mem_setOf_eq, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      revert j
      refine Fin.lastCases ?_ (fun i => ?_)
      · right; simp
      · left; simp [List.get_mem]
    · rintro (h | rfl)
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
        exact ⟨i.castSucc, by simp⟩
      · exact ⟨Fin.last _, by simp⟩

end CG

end L3

namespace L3

namespace CG

variable {n : ℕ} {wF wT : ℕ}

lemma unitary_mapC (gs : List (CG n)) (hv : ∀ g ∈ gs, g.Valid wF wT) :
    Circuit.unitary (gs.map (toApp (wF := wF) (wT := wT))) =
      permMat (fun z => gs.foldl (fun z g => g.fn z) z) := by
  unfold Circuit.unitary
  induction gs with
  | nil => exact permMat_id.symm
  | cons g gs ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.map_map]
    have ih' := ih (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
    simp only [List.map_map] at ih'
    rw [ih', embed_toApp' g (hv g List.mem_cons_self), permMat_mul]
    rfl

def LayerOK (wF wT : ℕ) (gs : List (CG n)) : Prop :=
  (∀ g ∈ gs, g.Valid wF wT) ∧ gs.Pairwise (fun g h => Disjoint g.wires h.wires)

open Classical in
noncomputable def mkLayer (wF wT : ℕ) (gs : List (CG n)) : Layer (gqacfGateSet wF wT) n :=
  if h : LayerOK wF wT gs then
    ⟨gs.map toApp, by
      rw [List.pairwise_map]
      refine h.2.imp_of_mem ?_
      intro a b ha hb hab
      rw [range_toApp' a (h.1 a ha), range_toApp' b (h.1 b hb)]
      exact hab⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayer_gates (gs : List (CG n)) (h : LayerOK wF wT gs) : (mkLayer wF wT gs).gates = gs.map toApp := by
  unfold mkLayer; rw [dif_pos h]

lemma mkLayer_len (gs : List (CG n)) : (mkLayer wF wT gs).gates.length ≤ gs.length := by
  unfold mkLayer
  split_ifs
  · simp
  · simp

noncomputable def mkLC (wF wT : ℕ) (ls : List (List (CG n))) : LayeredCircuit (gqacfGateSet wF wT) n :=
  ls.map (mkLayer wF wT)

lemma mkLC_depth (ls : List (List (CG n))) : (mkLC wF wT ls).depth = ls.length := by
  simp [mkLC, LayeredCircuit.depth]

lemma mkLC_size (ls : List (List (CG n))) : (mkLC wF wT ls).size ≤ (ls.map List.length).sum := by
  unfold mkLC LayeredCircuit.size
  rw [List.map_map]
  apply List.sum_le_sum
  intro gs _
  exact mkLayer_len gs

def evalC (ls : List (List (CG n))) (z : Qubits n) : Qubits n :=
  ls.foldl (fun z gs => gs.foldl (fun z g => g.fn z) z) z

lemma mkLC_unitary (ls : List (List (CG n))) (h : ∀ gs ∈ ls, LayerOK wF wT gs) :
    (mkLC wF wT ls).unitary = permMat (evalC ls) := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit mkLC
  have hflat : ((ls.map (mkLayer wF wT)).map Layer.gates).flatten = (ls.flatten).map toApp := by
    rw [List.map_map, List.map_flatten]
    congr 1
    apply List.map_congr_left
    intro gs hgs
    exact mkLayer_gates gs (h gs hgs)
  rw [hflat, unitary_mapC]
  · congr 1
    funext z
    unfold evalC
    rw [List.foldl_flatten]
  · intro g hg
    obtain ⟨gs, hgs, hg'⟩ := List.mem_flatten.mp hg
    exact (h gs hgs).1 g hg'

lemma evalC_append (l₁ l₂ : List (List (CG n))) (z : Qubits n) :
    evalC (l₁ ++ l₂) z = evalC l₂ (evalC l₁ z) := by
  unfold evalC; rw [List.foldl_append]

lemma cs_sub (g : CG n) (w : Fin n) (hw : w ∈ g.cs) : w ∈ g.wires := Or.inl hw
lemma ts_sub (g : CG n) (w : Fin n) (hw : w ∈ g.ts) : w ∈ g.wires := Or.inr hw

/-- one layer acts by independent xor-updates of its targets -/
lemma fold_layerC (gs : List (CG n)) (h : LayerOK wF wT gs) (z : Qubits n) (w : Fin n) :
    gs.foldl (fun z g => g.fn z) z w = xor (z w) (gs.any (fun g => decide (w ∈ g.ts) && g.cs.all z)) := by
  induction gs generalizing z with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨hv, hp⟩ := h
    rw [List.pairwise_cons] at hp
    have h' : LayerOK wF wT gs := ⟨fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'), hp.2⟩
    rw [List.foldl_cons, ih h' (g.fn z)]
    have hctrl : ∀ g' ∈ gs, g'.cs.all (g.fn z) = g'.cs.all z := by
      intro g' hg'
      apply ctrl_congr
      intro w' hw'
      apply fn_off
      intro hw''
      exact Set.disjoint_left.mp (hp.1 g' hg') (ts_sub g w' hw'') (cs_sub g' w' hw')
    have hany : (gs.any fun g' => decide (w ∈ g'.ts) && g'.cs.all (g.fn z)) =
        (gs.any fun g' => decide (w ∈ g'.ts) && g'.cs.all z) := by
      apply any_congr_mem
      intro g' hg'
      rw [hctrl g' hg']
    rw [hany, List.any_cons]
    by_cases hw : w ∈ g.ts
    · have hnone : (gs.any fun g' => decide (w ∈ g'.ts) && g'.cs.all z) = false := by
        rw [List.any_eq_false]
        intro g' hg'
        have : w ∉ g'.ts := fun h2 =>
          Set.disjoint_left.mp (hp.1 g' hg') (ts_sub g w hw) (ts_sub g' w h2)
        simp [this]
      rw [hnone]
      simp [fn, hw]
    · simp [fn, hw]

lemma layer_ctrl_fixedC (gs : List (CG n)) (h : LayerOK wF wT gs) (z : Qubits n) (g : CG n) (hg : g ∈ gs) :
    g.cs.all (gs.foldl (fun z g => g.fn z) z) = g.cs.all z := by
  apply ctrl_congr
  intro w hw
  rw [fold_layerC gs h]
  have : (gs.any fun g' => decide (w ∈ g'.ts) && g'.cs.all z) = false := by
    rw [List.any_eq_false]
    intro g' hg'
    have : w ∉ g'.ts := by
      intro he
      by_cases hgg : g' = g
      · subst hgg
        exact cs_ts_disj wF wT g' (h.1 g' hg') w hw he
      · obtain ⟨_, hp⟩ := h
        have hd : Disjoint g'.wires g.wires :=
          pw_mem _ (fun (a b : CG n) (hab : Disjoint a.wires b.wires) => hab.symm) gs hp g' hg' g hg hgg
        exact Set.disjoint_left.mp hd (ts_sub g' w he) (cs_sub g w hw)
    simp [this]
  rw [this, Bool.xor_false]

lemma layer_involC (gs : List (CG n)) (h : LayerOK wF wT gs) (z : Qubits n) :
    gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z) = z := by
  funext w
  rw [fold_layerC gs h, fold_layerC gs h]
  have : (gs.any fun g => decide (w ∈ g.ts) && g.cs.all (gs.foldl (fun z g => g.fn z) z)) =
      (gs.any fun g => decide (w ∈ g.ts) && g.cs.all z) := by
    apply any_congr_mem
    intro g hg
    rw [layer_ctrl_fixedC gs h z g hg]
  rw [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma evalC_reverse (ls : List (List (CG n))) (h : ∀ gs ∈ ls, LayerOK wF wT gs) (z : Qubits n) :
    evalC ls.reverse (evalC ls z) = z := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    rw [List.reverse_cons, evalC_append]
    have h1 : evalC (gs :: ls) z = evalC ls (gs.foldl (fun z g => g.fn z) z) := rfl
    rw [h1, ih (fun gs' hgs' => h gs' (List.mem_cons_of_mem _ hgs'))]
    show (gs.foldl (fun z g => g.fn z) (gs.foldl (fun z g => g.fn z) z)) = z
    exact layer_involC gs (h gs List.mem_cons_self) z

lemma fold_untouchedC (gs : List (CG n)) (w : Fin n) (hw : ∀ g ∈ gs, w ∉ g.ts) :
    ∀ z : Qubits n, gs.foldl (fun z g => g.fn z) z w = z w := by
  induction gs with
  | nil => intro z; rfl
  | cons g gs ih =>
    intro z
    rw [List.foldl_cons, ih (fun g' hg' => hw g' (List.mem_cons_of_mem _ hg'))]
    exact fn_off g z w (hw g List.mem_cons_self)

lemma evalC_untouched (ls : List (List (CG n))) (w : Fin n) (hw : ∀ gs ∈ ls, ∀ g ∈ gs, w ∉ g.ts) :
    ∀ z : Qubits n, evalC ls z w = z w := by
  induction ls with
  | nil => intro z; rfl
  | cons gs ls ih =>
    intro z
    show evalC ls (gs.foldl (fun z g => g.fn z) z) w = z w
    rw [ih (fun gs' hgs' => hw gs' (List.mem_cons_of_mem _ hgs')),
      fold_untouchedC gs w (hw gs List.mem_cons_self)]

end CG

end L3

namespace L3

section bary

lemma digits_bound (N : ℕ) (a : ℕ → ℕ) (ha : ∀ t, a t < N) (K : ℕ) :
    ∑ t ∈ Finset.range K, N ^ t * a t < N ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : a K + 1 ≤ N := ha K
    have h2 : 0 < N ^ K := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exfalso; have := ha 0; omega
      · positivity
    calc ∑ t ∈ Finset.range K, N ^ t * a t + N ^ K * a K < N ^ K + N ^ K * a K := by omega
      _ = N ^ K * (a K + 1) := by ring
      _ ≤ N ^ K * N := Nat.mul_le_mul_left _ h1

lemma digits_lt (N : ℕ) (a b : ℕ → ℕ) (ha : ∀ t, a t < N) (hb : ∀ t, b t < N) (K : ℕ) :
    ∑ t ∈ Finset.range K, N ^ t * a t < ∑ t ∈ Finset.range K, N ^ t * b t ↔
      ∃ t < K, a t < b t ∧ ∀ s, t < s → s < K → a s = b s := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      lex_lt _ _ _ _ (N ^ K) (digits_bound N a ha K) (digits_bound N b hb K), ih]
    constructor
    · rintro (h | ⟨h1, t, ht, h2, h3⟩)
      · exact ⟨K, by omega, h, fun s hs1 hs2 => by omega⟩
      · refine ⟨t, by omega, h2, fun s hs1 hs2 => ?_⟩
        rcases Nat.lt_or_ge s K with h | h
        · exact h3 s hs1 h
        · have : s = K := by omega
          subst this; exact h1
    · rintro ⟨t, ht, h2, h3⟩
      rcases Nat.lt_or_ge t K with h | h
      · right
        exact ⟨h3 K h (by omega), t, h, h2, fun s hs1 hs2 => h3 s hs1 (by omega)⟩
      · left
        have : t = K := by omega
        subst this; exact h2

lemma digits_eq (N : ℕ) (a b : ℕ → ℕ) (ha : ∀ t, a t < N) (hb : ∀ t, b t < N) (K : ℕ) :
    ∑ t ∈ Finset.range K, N ^ t * a t = ∑ t ∈ Finset.range K, N ^ t * b t ↔ ∀ t < K, a t = b t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      lex_eq _ _ _ _ (N ^ K) (digits_bound N a ha K) (digits_bound N b hb K), ih]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases Nat.lt_or_ge t K with h | h
      · exact h2 t h
      · have : t = K := by omega
        subst this; exact h1
    · intro h
      exact ⟨h K (by omega), fun t ht => h t (by omega)⟩

lemma blk_add (bits : ℕ → Bool) (a d j : ℕ) :
    blk bits (a + d) j = ∑ t ∈ Finset.range (2 ^ d), (2 ^ (2 ^ a)) ^ t * blk bits a (2 ^ d * j + t) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by ring, blk_succ, ih, ih]
    rw [show 2 ^ (d + 1) = 2 ^ d + 2 ^ d by ring, Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro t _
      congr 2; ring
    · apply Finset.sum_congr rfl
      intro t _
      rw [show (2 : ℕ) ^ (2 ^ (a + d)) = (2 ^ (2 ^ a)) ^ (2 ^ d) by rw [← pow_mul, ← pow_add]]
      rw [pow_add, show 2 ^ d * (2 * j + 1) + t = (2 ^ d + 2 ^ d) * j + (2 ^ d + t) by ring]
      ring

lemma EV_add (bx bm : ℕ → Bool) (a d j : ℕ) :
    EV bx bm (a + d) j = (List.finRange (2 ^ d)).all (fun s => EV bx bm a (2 ^ d * j + s)) := by
  unfold EV
  rw [blk_add, blk_add, Bool.eq_iff_iff, decide_eq_true_iff,
    digits_eq _ _ _ (fun t => blk_lt bx a _) (fun t => blk_lt bm a _), List.all_eq_true]
  constructor
  · intro h s _
    simp only [decide_eq_true_eq]
    exact h s.val s.isLt
  · intro h t ht
    have := h ⟨t, ht⟩ (List.mem_finRange _)
    simpa using this

lemma LV_add (bx bm : ℕ → Bool) (a d j : ℕ) :
    LV bx bm (a + d) j = (List.finRange (2 ^ d)).any (fun t => LV bx bm a (2 ^ d * j + t) &&
      ((List.finRange (2 ^ d)).filter (fun s => decide (t < s))).all (fun s => EV bx bm a (2 ^ d * j + s))) := by
  unfold LV
  rw [blk_add, blk_add, Bool.eq_iff_iff, decide_eq_true_iff,
    digits_lt _ _ _ (fun t => blk_lt bx a _) (fun t => blk_lt bm a _), List.any_eq_true]
  constructor
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨⟨t, ht⟩, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter,
      List.mem_finRange, true_and, EV]
    refine ⟨h1, fun s hs => ?_⟩
    exact h2 s.val hs s.isLt
  · rintro ⟨t, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_filter,
      List.mem_finRange, true_and, EV] at h
    refine ⟨t.val, t.isLt, h.1, fun s hs1 hs2 => ?_⟩
    exact h.2 ⟨s, hs2⟩ hs1

end bary

end L3

namespace L3

/-! ## A generic comparator register `m` inputs, one output, ancillas labelled by `A` -/

section greg

variable (m : ℕ) (A : Type) [Fintype A] [DecidableEq A]

abbrev NWg := m + 1 + Fintype.card A

noncomputable def eAg : A ≃ Fin (Fintype.card A) := Fintype.equivFin A

def inWg (j : Fin m) : Fin (NWg m A) := Fin.castAdd _ (Fin.castAdd 1 j)

def outWg : Fin (NWg m A) := Fin.castAdd _ (Fin.natAdd m (0 : Fin 1))

noncomputable def ancWg (q : A) : Fin (NWg m A) := Fin.natAdd (m + 1) (eAg A q)

noncomputable def asmg (x : Fin m → Bool) (b : Bool) (v : A → Bool) : Qubits (NWg m A) :=
  Fin.append (Fin.append x (fun _ : Fin 1 => b)) (fun k => v ((eAg A).symm k))

variable {m A}

lemma inWg_val (j : Fin m) : (inWg m A j).val = j.val := rfl
lemma outWg_val : (outWg m A).val = m := rfl
lemma ancWg_val (q : A) : (ancWg m A q).val = m + 1 + (eAg A q).val := rfl

@[simp] lemma inWg_eq_iff (j j' : Fin m) : inWg m A j = inWg m A j' ↔ j = j' := by
  constructor
  · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa [inWg_val] using this)
  · rintro rfl; rfl

@[simp] lemma ancWg_eq_iff (q q' : A) : ancWg m A q = ancWg m A q' ↔ q = q' := by
  constructor
  · intro h
    have := congrArg Fin.val h
    simp only [ancWg_val] at this
    exact (eAg A).injective (Fin.ext (by omega))
  · rintro rfl; rfl

@[simp] lemma inWg_eq_out (j : Fin m) : inWg m A j = outWg m A ↔ False := by
  constructor
  · intro h; have := congrArg Fin.val h; simp [inWg_val, outWg_val] at this; omega
  · intro h; exact h.elim

@[simp] lemma out_eq_inWg (j : Fin m) : outWg m A = inWg m A j ↔ False := by
  rw [eq_comm]; exact inWg_eq_out j

@[simp] lemma inWg_eq_anc (j : Fin m) (q : A) : inWg m A j = ancWg m A q ↔ False := by
  constructor
  · intro h; have := congrArg Fin.val h; simp [inWg_val, ancWg_val] at this; omega
  · intro h; exact h.elim

@[simp] lemma anc_eq_inWg (j : Fin m) (q : A) : ancWg m A q = inWg m A j ↔ False := by
  rw [eq_comm]; exact inWg_eq_anc j q

@[simp] lemma outWg_eq_anc (q : A) : outWg m A = ancWg m A q ↔ False := by
  constructor
  · intro h; have := congrArg Fin.val h; simp [outWg_val, ancWg_val] at this; omega
  · intro h; exact h.elim

@[simp] lemma anc_eq_outWg (q : A) : ancWg m A q = outWg m A ↔ False := by
  rw [eq_comm]; exact outWg_eq_anc q

lemma asmg_in (x : Fin m → Bool) (b : Bool) (v : A → Bool) (j : Fin m) :
    asmg m A x b v (inWg m A j) = x j := by
  simp [asmg, inWg, Fin.append_left]

lemma asmg_out (x : Fin m → Bool) (b : Bool) (v : A → Bool) : asmg m A x b v (outWg m A) = b := by
  simp [asmg, outWg, Fin.append_left, Fin.append_right]

lemma asmg_anc (x : Fin m → Bool) (b : Bool) (v : A → Bool) (q : A) :
    asmg m A x b v (ancWg m A q) = v q := by
  simp [asmg, ancWg, Fin.append_right]

lemma wireg_cases (w : Fin (NWg m A)) :
    (∃ j, w = inWg m A j) ∨ w = outWg m A ∨ ∃ q, w = ancWg m A q := by
  refine Fin.addCases (fun u => ?_) (fun k => ?_) w
  · refine Fin.addCases (fun j => ?_) (fun o => ?_) u
    · left; exact ⟨j, rfl⟩
    · right; left
      have : o = 0 := Subsingleton.elim _ _
      subst this; rfl
  · right; right
    exact ⟨(eAg A).symm k, by simp [ancWg]⟩

lemma stateg_eq (z : Qubits (NWg m A)) (x : Fin m → Bool) (b : Bool) (v : A → Bool)
    (hx : ∀ j, z (inWg m A j) = x j) (hb : z (outWg m A) = b) (hv : ∀ q, z (ancWg m A q) = v q) :
    z = asmg m A x b v := by
  funext w
  rcases wireg_cases w with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
  · rw [asmg_in, hx]
  · rw [asmg_out, hb]
  · rw [asmg_anc, hv]

end greg

end L3

namespace L3

section wcomp

variable (m l β : ℕ)

abbrev AncW := (Bool × Node l) ⊕ (Node l × Fin (2 ^ β)) ⊕ (Node l × Fin (2 ^ β) × Fin (2 ^ β))

noncomputable instance instDecAncW : DecidableEq (AncW l β) := Classical.decEq _

abbrev RW := NWg m (AncW l β)

variable {m l β}

noncomputable def eW (v : Node l) : Fin (RW m l β) := ancWg m (AncW l β) (Sum.inl (false, v))
noncomputable def lW (v : Node l) : Fin (RW m l β) := ancWg m (AncW l β) (Sum.inl (true, v))
noncomputable def tW (v : Node l) (t : Fin (2 ^ β)) : Fin (RW m l β) :=
  ancWg m (AncW l β) (Sum.inr (Sum.inl (v, t)))
noncomputable def cpW (v : Node l) (s c : Fin (2 ^ β)) : Fin (RW m l β) :=
  ancWg m (AncW l β) (Sum.inr (Sum.inr (v, s, c)))

lemma chd_bound (a b j s : ℕ) (hab : a ≤ b) (hb : b ≤ l) (hj : j < 2 ^ (l - b)) (hs : s < 2 ^ (b - a)) :
    2 ^ (b - a) * j + s < 2 ^ (l - a) := by
  have h1 : 2 ^ (b - a) * j + s < 2 ^ (b - a) * (j + 1) := by rw [mul_add, mul_one]; omega
  have h2 : 2 ^ (b - a) * (j + 1) ≤ 2 ^ (b - a) * 2 ^ (l - b) := Nat.mul_le_mul_left _ hj
  have h3 : 2 ^ (b - a) * 2 ^ (l - b) = 2 ^ (l - a) := by rw [← pow_add]; congr 1; omega
  omega

lemma divmod_inj (B j j' s s' : ℕ) (hs : s < B) (hs' : s' < B) (h : B * j + s = B * j' + s') :
    j = j' ∧ s = s' := by
  have hB : 0 < B := by omega
  have e1 : (B * j + s) / B = j := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hs, zero_add]
  have e2 : (B * j' + s') / B = j' := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hs', zero_add]
  have hj : j = j' := by rw [← e1, ← e2, h]
  subst hj
  exact ⟨rfl, by omega⟩

/-- the parent node `(b, j)` and its `s`-th child at level `a` -/
def parN (b : ℕ) (hb : b ≤ l) (j : Fin (2 ^ (l - b))) : Node l := nd b j.val hb j.isLt

def chdN (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l) (j : Fin (2 ^ (l - b))) (s : Fin (2 ^ (b - a))) : Node l :=
  nd a (2 ^ (b - a) * j.val + s.val) (by omega) (chd_bound a b j.val s.val hab hb j.isLt s.isLt)

def embB (a b : ℕ) (hd : b ≤ a + β) (s : Fin (2 ^ (b - a))) : Fin (2 ^ β) :=
  ⟨s.val, lt_of_lt_of_le s.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))⟩

variable (a b : ℕ) (hab : a < b) (hb : b ≤ l) (hd : b ≤ a + β)

/-- fan-out copies of the children's equality bits -/
noncomputable def LF : List (CG (RW m l β)) :=
  (List.finRange (2 ^ (l - b))).flatMap (fun j => (List.finRange (2 ^ (b - a))).map (fun s =>
    CG.fo (eW (chdN a b hab.le hb j s))
      ((List.finRange (2 ^ (b - a))).map (fun c => cpW (parN b hb j) (embB a b hd s) (embB a b hd c)))))

/-- the terms `L_t ∧ ⋀_{s>t} E_s` and the parent's equality bit -/
noncomputable def LT : List (CG (RW m l β)) :=
  (List.finRange (2 ^ (l - b))).flatMap (fun j =>
    (List.finRange (2 ^ (b - a))).map (fun t =>
      CG.gt (lW (chdN a b hab.le hb j t) :: ((List.finRange (2 ^ (b - a))).filter (fun s => decide (t < s))).map
        (fun s => cpW (parN b hb j) (embB a b hd s) (embB a b hd t))) (tW (parN b hb j) (embB a b hd t))) ++
    [CG.gt ((List.finRange (2 ^ (b - a))).map (fun s => cpW (parN b hb j) (embB a b hd s) (embB a b hd s)))
      (eW (parN b hb j))])

noncomputable def LX1 : List (CG (RW m l β)) :=
  (List.finRange (2 ^ (l - b))).flatMap (fun j =>
    (List.finRange (2 ^ (b - a))).map (fun t => CG.x (tW (parN b hb j) (embB a b hd t))))

noncomputable def LO : List (CG (RW m l β)) :=
  (List.finRange (2 ^ (l - b))).map (fun j =>
    CG.gt ((List.finRange (2 ^ (b - a))).map (fun t => tW (parN b hb j) (embB a b hd t))) (lW (parN b hb j)))

noncomputable def LX2 : List (CG (RW m l β)) :=
  (List.finRange (2 ^ (l - b))).flatMap (fun j =>
    CG.x (lW (parN b hb j)) :: (List.finRange (2 ^ (b - a))).map (fun t => CG.x (tW (parN b hb j) (embB a b hd t))))

noncomputable def stepL : List (List (CG (RW m l β))) :=
  [LF a b hab hb hd, LT a b hab hb hd, LX1 a b hb hd, LO a b hb hd, LX2 a b hb hd]

end wcomp

end L3

namespace L3

section wcomp2

variable {m l β : ℕ}

@[simp] lemma eW_eq_iff (v v' : Node l) : eW (m := m) (β := β) v = eW v' ↔ v = v' := by simp [eW]
@[simp] lemma lW_eq_iff (v v' : Node l) : lW (m := m) (β := β) v = lW v' ↔ v = v' := by simp [lW]
@[simp] lemma tW_eq_iff (v v' : Node l) (t t' : Fin (2 ^ β)) :
    tW (m := m) v t = tW v' t' ↔ v = v' ∧ t = t' := by simp [tW]
@[simp] lemma cpW_eq_iff (v v' : Node l) (s s' c c' : Fin (2 ^ β)) :
    cpW (m := m) v s c = cpW v' s' c' ↔ v = v' ∧ s = s' ∧ c = c' := by simp [cpW]
@[simp] lemma eW_eq_lW (v v' : Node l) : eW (m := m) (β := β) v = lW v' ↔ False := by simp [eW, lW]
@[simp] lemma lW_eq_eW (v v' : Node l) : lW (m := m) (β := β) v = eW v' ↔ False := by simp [eW, lW]
@[simp] lemma eW_eq_tW (v v' : Node l) t : eW (m := m) (β := β) v = tW v' t ↔ False := by simp [eW, tW]
@[simp] lemma tW_eq_eW (v v' : Node l) t : tW (m := m) (β := β) v' t = eW v ↔ False := by simp [eW, tW]
@[simp] lemma lW_eq_tW (v v' : Node l) t : lW (m := m) (β := β) v = tW v' t ↔ False := by simp [lW, tW]
@[simp] lemma tW_eq_lW (v v' : Node l) t : tW (m := m) (β := β) v' t = lW v ↔ False := by simp [lW, tW]
@[simp] lemma eW_eq_cpW (v v' : Node l) s c : eW (m := m) (β := β) v = cpW v' s c ↔ False := by simp [eW, cpW]
@[simp] lemma cpW_eq_eW (v v' : Node l) s c : cpW (m := m) (β := β) v' s c = eW v ↔ False := by simp [eW, cpW]
@[simp] lemma lW_eq_cpW (v v' : Node l) s c : lW (m := m) (β := β) v = cpW v' s c ↔ False := by simp [lW, cpW]
@[simp] lemma cpW_eq_lW (v v' : Node l) s c : cpW (m := m) (β := β) v' s c = lW v ↔ False := by simp [lW, cpW]
@[simp] lemma tW_eq_cpW (v v' : Node l) t s c : tW (m := m) (β := β) v t = cpW v' s c ↔ False := by simp [tW, cpW]
@[simp] lemma cpW_eq_tW (v v' : Node l) t s c : cpW (m := m) (β := β) v' s c = tW v t ↔ False := by simp [tW, cpW]

@[simp] lemma parN_eq_iff (b : ℕ) (hb : b ≤ l) (j j' : Fin (2 ^ (l - b))) :
    parN b hb j = parN b hb j' ↔ j = j' := by
  simp [parN, Fin.ext_iff]

@[simp] lemma chdN_eq_iff (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l) (j j' : Fin (2 ^ (l - b)))
    (s s' : Fin (2 ^ (b - a))) : chdN a b hab hb j s = chdN a b hab hb j' s' ↔ j = j' ∧ s = s' := by
  simp only [chdN, nd_eq_iff, true_and, Fin.ext_iff]
  constructor
  · intro h; exact divmod_inj _ _ _ _ _ s.isLt s'.isLt h
  · rintro ⟨h1, h2⟩; rw [h1, h2]

@[simp] lemma chdN_eq_parN (a b : ℕ) (hab : a < b) (hb : b ≤ l) (j j' : Fin (2 ^ (l - b)))
    (s : Fin (2 ^ (b - a))) : chdN a b hab.le hb j s = parN b hb j' ↔ False := by
  simp only [chdN, parN, nd_eq_iff, iff_false, not_and]; intro h; omega

@[simp] lemma parN_eq_chdN (a b : ℕ) (hab : a < b) (hb : b ≤ l) (j j' : Fin (2 ^ (l - b)))
    (s : Fin (2 ^ (b - a))) : parN b hb j' = chdN a b hab.le hb j s ↔ False := by
  rw [eq_comm]; exact chdN_eq_parN a b hab hb j j' s

@[simp] lemma embB_eq_iff (a b : ℕ) (hd : b ≤ a + β) (s s' : Fin (2 ^ (b - a))) :
    embB a b hd s = embB a b hd s' ↔ s = s' := by
  simp [embB, Fin.ext_iff]

end wcomp2

end L3

namespace L3

section wstep

lemma any1_unique {N : ℕ} (F : Fin N → Bool) (j0 : Fin N) (h : ∀ j, F j = true → j = j0) :
    (List.finRange N).any F = F j0 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩; rw [← h j hj]; exact hj
  · intro h0; exact ⟨j0, List.mem_finRange _, h0⟩

lemma any1_none {N : ℕ} (F : Fin N → Bool) (h : ∀ j, F j = false) : (List.finRange N).any F = false := by
  rw [List.any_eq_false]; intro j _; simp [h j]

lemma any2_unique {N K : ℕ} (F : Fin N → Fin K → Bool) (j0 : Fin N) (s0 : Fin K)
    (h : ∀ j s, F j s = true → j = j0 ∧ s = s0) :
    (List.finRange N).any (fun j => (List.finRange K).any (fun s => F j s)) = F j0 s0 := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    rw [List.any_eq_true] at hj
    obtain ⟨s, _, hs⟩ := hj
    obtain ⟨rfl, rfl⟩ := h j s hs
    exact hs
  · intro h0
    exact ⟨j0, List.mem_finRange _, List.any_eq_true.mpr ⟨s0, List.mem_finRange _, h0⟩⟩

lemma any2_none {N K : ℕ} (F : Fin N → Fin K → Bool) (h : ∀ j s, F j s = false) :
    (List.finRange N).any (fun j => (List.finRange K).any (fun s => F j s)) = false := by
  rw [List.any_eq_false]; intro j _
  have : (List.finRange K).any (fun s => F j s) = false := by
    rw [List.any_eq_false]; intro s _; simp [h j s]
  rw [this]; simp

variable {m l β : ℕ}

/-- a layer whose targets are ancillas acts on assembled states label-wise -/
lemma fold_asmg {wF wT : ℕ} (gs : List (CG (RW m l β))) (hok : CG.LayerOK wF wT gs) (x : Fin m → Bool)
    (b : Bool) (v v' : AncW l β → Bool) (htg : ∀ g ∈ gs, ∀ w ∈ g.ts, ∃ q, w = ancWg m (AncW l β) q)
    (hv : ∀ q, xor (v q) (gs.any (fun g => decide (ancWg m (AncW l β) q ∈ g.ts) &&
      g.cs.all (asmg m (AncW l β) x b v))) = v' q) :
    gs.foldl (fun z g => g.fn z) (asmg m (AncW l β) x b v) = asmg m (AncW l β) x b v' := by
  apply stateg_eq
  · intro j
    rw [CG.fold_layerC gs hok, asmg_in]
    have : (gs.any fun g => decide (inWg m (AncW l β) j ∈ g.ts) && g.cs.all (asmg m (AncW l β) x b v)) = false := by
      rw [List.any_eq_false]
      intro g hg
      have : inWg m (AncW l β) j ∉ g.ts := by
        intro h; obtain ⟨q, hq⟩ := htg g hg _ h; simp at hq
      simp [this]
    rw [this, Bool.xor_false]
  · rw [CG.fold_layerC gs hok, asmg_out]
    have : (gs.any fun g => decide (outWg m (AncW l β) ∈ g.ts) && g.cs.all (asmg m (AncW l β) x b v)) = false := by
      rw [List.any_eq_false]
      intro g hg
      have : outWg m (AncW l β) ∉ g.ts := by
        intro h; obtain ⟨q, hq⟩ := htg g hg _ h; simp at hq
      simp [this]
    rw [this, Bool.xor_false]
  · intro q
    rw [CG.fold_layerC gs hok, asmg_anc]
    exact hv q

end wstep

end L3

namespace L3

section wok

variable {m l β : ℕ}

lemma pw_flat {α : Type} {N : ℕ} (f : Fin N → List α) (R : α → α → Prop)
    (h1 : ∀ j, (f j).Pairwise R) (h2 : ∀ j j', j ≠ j' → ∀ g ∈ f j, ∀ g' ∈ f j', R g g') :
    ((List.finRange N).flatMap f).Pairwise R := by
  rw [List.pairwise_flatMap]
  exact ⟨fun j _ => h1 j, nodup_pw _ (fun j j' hjj' => h2 j j' hjj')⟩

lemma pw_mapF {α : Type} {K : ℕ} (G : Fin K → α) (R : α → α → Prop)
    (h : ∀ s s', s ≠ s' → R (G s) (G s')) : ((List.finRange K).map G).Pairwise R := by
  rw [List.pairwise_map]; exact nodup_pw _ h

lemma disj_of {n : ℕ} (g g' : CG n) (h : ∀ w, w ∈ g.cs ∨ w ∈ g.ts → w ∈ g'.cs ∨ w ∈ g'.ts → False) :
    Disjoint g.wires g'.wires := by
  rw [Set.disjoint_left]
  intro w hw hw'
  exact h w hw hw'

variable (a b : ℕ) (hab : a < b) (hb : b ≤ l) (hd : b ≤ a + β)

lemma LF_ok (hβ : 1 ≤ β) : CG.LayerOK (2 ^ β) (2 ^ β) (LF (m := m) a b hab hb hd) := by
  constructor
  · intro g hg
    simp only [LF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hg
    obtain ⟨j, s, rfl⟩ := hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply List.Nodup.map _ (List.nodup_finRange _)
      intro c c' h; simpa using h
    · simp
    · simp [Nat.one_le_two_pow]
    · simp only [List.length_map, List.length_finRange]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · apply pw_flat
    · intro j
      apply pw_mapF
      intro s s' hss
      apply disj_of
      intro w h1 h2
      simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at h1 h2
      rcases h1 with rfl | ⟨c, rfl⟩ <;> rcases h2 with h2 | ⟨c', h2⟩ <;> simp_all
    · intro j j' hjj g hg g' hg'
      simp only [List.mem_map, List.mem_finRange, true_and] at hg hg'
      obtain ⟨s, rfl⟩ := hg
      obtain ⟨s', rfl⟩ := hg'
      apply disj_of
      intro w h1 h2
      simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at h1 h2
      rcases h1 with rfl | ⟨c, rfl⟩ <;> rcases h2 with h2 | ⟨c', h2⟩ <;> simp_all


def ownJ (j : Fin (2 ^ (l - b))) (w : Fin (RW m l β)) : Prop :=
  (∃ t, w = lW (chdN a b hab.le hb j t)) ∨ (∃ s c, w = cpW (parN b hb j) s c) ∨
    (∃ t, w = tW (parN b hb j) t) ∨ w = eW (parN b hb j)

lemma ownJ_unique (j j' : Fin (2 ^ (l - b))) (w : Fin (RW m l β)) (h : ownJ (m := m) a b hab hb j w)
    (h' : ownJ (m := m) a b hab hb j' w) : j = j' := by
  unfold ownJ at h h'
  rcases h with ⟨t, rfl⟩ | ⟨s, c, rfl⟩ | ⟨t, rfl⟩ | rfl <;>
    rcases h' with ⟨t', h'⟩ | ⟨s', c', h'⟩ | ⟨t', h'⟩ | h' <;> simp_all

lemma LT_ok (hβ : 1 ≤ β) : CG.LayerOK (2 ^ β) (2 ^ β) (LT (m := m) a b hab hb hd) := by
  have hBd : 2 ^ (b - a) ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · intro g hg
    simp only [LT, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_map,
      List.mem_singleton] at hg
    obtain ⟨j, ⟨t, rfl⟩ | rfl⟩ := hg
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨by simp, ?_⟩
        apply List.Nodup.map _ ((List.nodup_finRange _).filter _)
        intro c c' h; simpa using h
      · simp
      · simp
      · simp only [List.length_cons, List.length_map]
        have h2 : (List.filter (fun s => decide (t < s)) (List.finRange (2 ^ (b - a)))).length <
            2 ^ (b - a) := by
          apply lt_of_lt_of_le _ (le_of_eq (List.length_finRange (n := 2 ^ (b - a))))
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨t, List.mem_finRange _, by simp⟩
        omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · apply List.Nodup.map _ (List.nodup_finRange _)
        intro c c' h; simpa using h
      · simp
      · simp [Nat.one_le_two_pow]
      · simpa using hBd
  · apply pw_flat
    · intro j
      rw [List.pairwise_append]
      refine ⟨?_, by simp, ?_⟩
      · apply pw_mapF
        intro s s' hss
        apply disj_of
        intro w h1 h2
        simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_cons, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with (rfl | ⟨c, _, rfl⟩) | rfl <;> rcases h2 with (h2 | ⟨c', _, h2⟩) | h2 <;> simp_all
      · intro g hg g' hg'
        simp only [List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hg hg'
        obtain ⟨s, rfl⟩ := hg
        subst hg'
        apply disj_of
        intro w h1 h2
        simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_cons, List.mem_map, List.mem_filter,
          List.mem_finRange, true_and, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with (rfl | ⟨c, hc, rfl⟩) | rfl <;> rcases h2 with ⟨c', h2⟩ | h2 <;> simp_all
        all_goals (obtain ⟨h3, h4⟩ := h2; rw [← h3, h4] at hc; exact lt_irrefl _ hc)
    · intro j j' hjj g hg g' hg'
      apply disj_of
      intro w h1 h2
      apply hjj
      apply ownJ_unique (m := m) a b hab hb j j' w
      · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hg
        unfold ownJ
        rcases hg with ⟨s, rfl⟩ | rfl <;>
          simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_cons, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, List.not_mem_nil, or_false] at h1
        · rcases h1 with (rfl | ⟨c, _, rfl⟩) | rfl
          · exact Or.inl ⟨s, rfl⟩
          · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
        · rcases h1 with ⟨c, rfl⟩ | rfl
          · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr rfl))
      · simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_singleton] at hg'
        unfold ownJ
        rcases hg' with ⟨s, rfl⟩ | rfl <;>
          simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_cons, List.mem_map, List.mem_filter,
            List.mem_finRange, true_and, List.not_mem_nil, or_false] at h2
        · rcases h2 with (rfl | ⟨c, _, rfl⟩) | rfl
          · exact Or.inl ⟨s, rfl⟩
          · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
        · rcases h2 with ⟨c, rfl⟩ | rfl
          · exact Or.inr (Or.inl ⟨_, _, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr rfl))

lemma LX1_ok : CG.LayerOK (2 ^ β) (2 ^ β) (LX1 (m := m) a b hb hd) := by
  constructor
  · intro g hg
    simp only [LX1, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hg
    obtain ⟨j, t, rfl⟩ := hg
    trivial
  · apply pw_flat
    · intro j; apply pw_mapF; intro s s' hss
      apply disj_of; intro w h1 h2
      simp only [CG.cs, CG.ts, List.mem_singleton, List.not_mem_nil, false_or] at h1 h2
      subst h1; simp_all
    · intro j j' hjj g hg g' hg'
      simp only [List.mem_map, List.mem_finRange, true_and] at hg hg'
      obtain ⟨s, rfl⟩ := hg; obtain ⟨s', rfl⟩ := hg'
      apply disj_of; intro w h1 h2
      simp only [CG.cs, CG.ts, List.mem_singleton, List.not_mem_nil, false_or] at h1 h2
      subst h1; simp_all

lemma LO_ok (hβ : 1 ≤ β) : CG.LayerOK (2 ^ β) (2 ^ β) (LO (m := m) a b hb hd) := by
  have hBd : 2 ^ (b - a) ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) (by omega)
  constructor
  · intro g hg
    simp only [LO, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply List.Nodup.map _ (List.nodup_finRange _)
      intro c c' h; simpa using h
    · simp
    · simp [Nat.one_le_two_pow]
    · simpa using hBd
  · apply pw_mapF; intro j j' hjj
    apply disj_of; intro w h1 h2
    simp only [CG.cs, CG.ts, List.mem_singleton, List.mem_map, List.mem_finRange, true_and] at h1 h2
    rcases h1 with ⟨c, rfl⟩ | rfl <;> rcases h2 with ⟨c', h2⟩ | h2 <;> simp_all

lemma LX2_ok : CG.LayerOK (2 ^ β) (2 ^ β) (LX2 (m := m) a b hb hd) := by
  constructor
  · intro g hg
    simp only [LX2, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_map] at hg
    obtain ⟨j, rfl | ⟨t, rfl⟩⟩ := hg <;> trivial
  · apply pw_flat
    · intro j
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro g hg
        simp only [List.mem_map, List.mem_finRange, true_and] at hg
        obtain ⟨t, rfl⟩ := hg
        apply disj_of; intro w h1 h2
        simp only [CG.cs, CG.ts, List.mem_singleton, List.not_mem_nil, false_or] at h1 h2
        subst h1; simp_all
      · apply pw_mapF; intro s s' hss
        apply disj_of; intro w h1 h2
        simp only [CG.cs, CG.ts, List.mem_singleton, List.not_mem_nil, false_or] at h1 h2
        subst h1; simp_all
    · intro j j' hjj g hg g' hg'
      simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hg hg'
      apply disj_of; intro w h1 h2
      rcases hg with rfl | ⟨s, rfl⟩ <;> rcases hg' with rfl | ⟨s', rfl⟩ <;>
        simp only [CG.cs, CG.ts, List.mem_singleton, List.not_mem_nil, false_or] at h1 h2 <;>
        subst h1 <;> simp_all

lemma stepL_ok (hβ : 1 ≤ β) : ∀ gs ∈ stepL (m := m) a b hab hb hd, CG.LayerOK (2 ^ β) (2 ^ β) gs := by
  intro gs hgs
  simp only [stepL, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with rfl | rfl | rfl | rfl | rfl
  · exact LF_ok a b hab hb hd hβ
  · exact LT_ok a b hab hb hd hβ
  · exact LX1_ok a b hb hd
  · exact LO_ok a b hb hd hβ
  · exact LX2_ok a b hb hd

end wok

end L3

namespace L3

section wevalstep

variable {m l β : ℕ}

lemma parN_eq_node (b : ℕ) (hb : b ≤ l) (j : Fin (2 ^ (l - b))) (v : Node l) :
    parN b hb j = v ↔ v.1.1.val = b ∧ v.1.2.val = j.val := by
  rcases v with ⟨⟨r, jj⟩, hv⟩
  simp only [parN, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩

lemma chdN_eq_node (a b : ℕ) (hab : a ≤ b) (hb : b ≤ l) (j : Fin (2 ^ (l - b))) (s : Fin (2 ^ (b - a)))
    (v : Node l) : chdN a b hab hb j s = v ↔ v.1.1.val = a ∧ v.1.2.val = 2 ^ (b - a) * j.val + s.val := by
  rcases v with ⟨⟨r, jj⟩, hv⟩
  simp only [chdN, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩

lemma embB_eq (a b : ℕ) (hd : b ≤ a + β) (s : Fin (2 ^ (b - a))) (s' : Fin (2 ^ β)) :
    embB a b hd s = s' ↔ s'.val = s.val := by
  simp only [embB, Fin.ext_iff]; exact eq_comm

lemma node_eq_parN (b : ℕ) (hb : b ≤ l) (j : Fin (2 ^ (l - b))) (v : Node l) :
    v = parN b hb j ↔ v.1.1.val = b ∧ v.1.2.val = j.val := by
  rw [eq_comm]; exact parN_eq_node b hb j v

lemma any_unique_gate {n : ℕ} (gs : List (CG n)) (w : Fin n) (g0 : CG n) (hg0 : g0 ∈ gs) (hw0 : w ∈ g0.ts)
    (huniq : ∀ g ∈ gs, w ∈ g.ts → g = g0) (z : Qubits n) :
    gs.any (fun g => decide (w ∈ g.ts) && g.cs.all z) = g0.cs.all z := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← huniq g hg h.1]; exact h.2
  · intro h
    exact ⟨g0, hg0, by simp [hw0, h]⟩

lemma any_no_gate {n : ℕ} (gs : List (CG n)) (w : Fin n) (h : ∀ g ∈ gs, w ∉ g.ts) (z : Qubits n) :
    gs.any (fun g => decide (w ∈ g.ts) && g.cs.all z) = false := by
  rw [List.any_eq_false]
  intro g hg
  simp [h g hg]

lemma node_bound (b : ℕ) (v : Node l) (h : v.1.1.val = b) : v.1.2.val < 2 ^ (l - b) := by
  rw [← h]; exact v.2

variable (bx bm : ℕ → Bool) (a b : ℕ) (hab : a < b) (hb : b ≤ l) (hd : b ≤ a + β)

/-- labels after the fan-out layer -/
def wv1 (v0 : AncW l β → Bool) : AncW l β → Bool
  | Sum.inr (Sum.inr (v, s, c)) =>
      if v.1.1.val = b ∧ s.val < 2 ^ (b - a) ∧ c.val < 2 ^ (b - a) then
        EV bx bm a (2 ^ (b - a) * v.1.2.val + s.val) else v0 (Sum.inr (Sum.inr (v, s, c)))
  | q => v0 q

/-- the invariant: level `a` summaries are correct and level `b` labels are clean -/
def invA (v0 : AncW l β → Bool) : Prop :=
  (∀ v : Node l, v.1.1.val = a → v0 (Sum.inl (false, v)) = EV bx bm a v.1.2.val ∧
    v0 (Sum.inl (true, v)) = LV bx bm a v.1.2.val) ∧
  (∀ v : Node l, v.1.1.val = b → (∀ bit, v0 (Sum.inl (bit, v)) = false) ∧
    (∀ t, v0 (Sum.inr (Sum.inl (v, t))) = false) ∧ (∀ s c, v0 (Sum.inr (Sum.inr (v, s, c))) = false))

lemma LF_eval (x : Fin m → Bool) (bb : Bool) (v0 : AncW l β → Bool) (hinv : invA bx bm a b v0) (hβ : 1 ≤ β) :
    (LF (m := m) a b hab hb hd).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb v0) =
      asmg m (AncW l β) x bb (wv1 bx bm a b v0) := by
  apply fold_asmg _ (LF_ok a b hab hb hd hβ)
  · intro g hg w hw
    simp only [LF, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hg
    obtain ⟨j, s, rfl⟩ := hg
    simp only [CG.ts, List.mem_map, List.mem_finRange, true_and] at hw
    obtain ⟨c, rfl⟩ := hw
    exact ⟨_, rfl⟩
  · intro q
    simp only [LF, List.any_flatMap, List.any_map, Function.comp_def, CG.ts, CG.cs, List.all_cons,
      List.all_nil, Bool.and_true]
    rcases q with ⟨bit, v⟩ | ⟨v, t⟩ | ⟨v, s', c'⟩
    · rw [any2_none]
      · simp [wv1]
      · intro j s
        simp [eW, lW, cpW]
    · rw [any2_none]
      · simp [wv1]
      · intro j s
        simp [tW, cpW]
    · by_cases hq : v.1.1.val = b ∧ s'.val < 2 ^ (b - a) ∧ c'.val < 2 ^ (b - a)
      · have hjb := node_bound b v hq.1
        rw [any2_unique _ ⟨v.1.2.val, hjb⟩ ⟨s'.val, hq.2.1⟩]
        · have hmem : ancWg m (AncW l β) (Sum.inr (Sum.inr (v, s', c'))) ∈
              (List.finRange (2 ^ (b - a))).map (fun c => cpW (m := m)
                (parN b hb ⟨v.1.2.val, hjb⟩) (embB a b hd ⟨s'.val, hq.2.1⟩) (embB a b hd c)) := by
            rw [List.mem_map]
            refine ⟨⟨c'.val, hq.2.2⟩, List.mem_finRange _, ?_⟩
            simp only [cpW, ancWg_eq_iff, Sum.inr.injEq, Prod.mk.injEq]
            refine ⟨(parN_eq_node b hb _ v).mpr ⟨hq.1, rfl⟩, ?_, ?_⟩ <;> simp [embB, Fin.ext_iff]
          simp only [hmem, decide_true, Bool.true_and]
          have hch := (hinv.1 (chdN a b hab.le hb ⟨v.1.2.val, hjb⟩ ⟨s'.val, hq.2.1⟩) (by simp [chdN, nd])).1
          rw [eW, asmg_anc, hch]
          simp only [wv1, hq, and_self, if_true]
          rw [(hinv.2 v hq.1).2.2 s' c', Bool.false_xor]
          simp [chdN, nd]
        · intro j s h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_map, List.mem_finRange, true_and] at h
          obtain ⟨⟨c, hc⟩, -⟩ := h
          simp only [cpW, ancWg_eq_iff, Sum.inr.injEq, Prod.mk.injEq, parN_eq_node, embB_eq] at hc
          exact ⟨Fin.ext hc.1.2.symm, Fin.ext hc.2.1.symm⟩
      · rw [any2_none]
        · simp only [wv1, hq, if_false, Bool.xor_false]
        · intro j s
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, List.mem_map, List.mem_finRange,
            true_and, not_exists]
          left
          intro c hc
          simp only [cpW, ancWg_eq_iff, Sum.inr.injEq, Prod.mk.injEq, parN_eq_node, embB_eq] at hc
          apply hq
          refine ⟨hc.1.1, ?_, ?_⟩
          · rw [hc.2.1]; exact s.isLt
          · rw [hc.2.2]; exact c.isLt


/-- the term value `L_t ∧ ⋀_{s>t} E_s` for the parent with index `jj` -/
def Tf (jj : ℕ) (t : Fin (2 ^ (b - a))) : Bool :=
  LV bx bm a (2 ^ (b - a) * jj + t.val) &&
    ((List.finRange (2 ^ (b - a))).filter (fun s => decide (t < s))).all
      (fun s => EV bx bm a (2 ^ (b - a) * jj + s.val))

/-- labels after the term layer -/
def wv2 (v0 : AncW l β → Bool) : AncW l β → Bool
  | Sum.inl (false, v) => if v.1.1.val = b then EV bx bm b v.1.2.val else wv1 bx bm a b v0 (Sum.inl (false, v))
  | Sum.inr (Sum.inl (v, t)) =>
      if h : v.1.1.val = b ∧ t.val < 2 ^ (b - a) then Tf bx bm a b v.1.2.val ⟨t.val, h.2⟩
      else wv1 bx bm a b v0 (Sum.inr (Sum.inl (v, t)))
  | q => wv1 bx bm a b v0 q

/-- the gates of the term layer -/
noncomputable def termG (j : Fin (2 ^ (l - b))) (t : Fin (2 ^ (b - a))) : CG (RW m l β) :=
  CG.gt (lW (chdN a b hab.le hb j t) :: ((List.finRange (2 ^ (b - a))).filter (fun s => decide (t < s))).map
    (fun s => cpW (parN b hb j) (embB a b hd s) (embB a b hd t))) (tW (parN b hb j) (embB a b hd t))

noncomputable def EG (j : Fin (2 ^ (l - b))) : CG (RW m l β) :=
  CG.gt ((List.finRange (2 ^ (b - a))).map (fun s => cpW (parN b hb j) (embB a b hd s) (embB a b hd s)))
    (eW (parN b hb j))

lemma LT_eq : LT (m := m) a b hab hb hd =
    (List.finRange (2 ^ (l - b))).flatMap (fun j =>
      (List.finRange (2 ^ (b - a))).map (termG (m := m) a b hab hb hd j) ++ [EG (m := m) a b hb hd j]) := rfl

lemma mem_LT (g : CG (RW m l β)) : g ∈ LT (m := m) a b hab hb hd ↔
    ∃ j, (∃ t, g = termG (m := m) a b hab hb hd j t) ∨ g = EG (m := m) a b hb hd j := by
  rw [LT_eq]
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_map,
    List.mem_singleton]
  constructor
  · rintro ⟨j, ⟨t, rfl⟩ | rfl⟩
    · exact ⟨j, Or.inl ⟨t, rfl⟩⟩
    · exact ⟨j, Or.inr rfl⟩
  · rintro ⟨j, ⟨t, rfl⟩ | rfl⟩
    · exact ⟨j, Or.inl ⟨t, rfl⟩⟩
    · exact ⟨j, Or.inr rfl⟩

lemma LT_eval (x : Fin m → Bool) (bb : Bool) (v0 : AncW l β → Bool) (hinv : invA bx bm a b v0) (hβ : 1 ≤ β) :
    (LT (m := m) a b hab hb hd).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb (wv1 bx bm a b v0)) =
      asmg m (AncW l β) x bb (wv2 bx bm a b v0) := by
  apply fold_asmg _ (LT_ok a b hab hb hd hβ)
  · intro g hg w hw
    rw [mem_LT] at hg
    obtain ⟨j, ⟨t, rfl⟩ | rfl⟩ := hg <;>
      simp only [termG, EG, CG.ts, List.mem_singleton] at hw <;> subst hw <;> exact ⟨_, rfl⟩
  · intro q
    rcases q with ⟨bit, v⟩ | ⟨v, t⟩ | ⟨v, s', c'⟩
    · cases bit
      · by_cases hq : v.1.1.val = b
        · have hjb := node_bound b v hq
          set j0 : Fin (2 ^ (l - b)) := ⟨v.1.2.val, hjb⟩
          have hv : v = parN b hb j0 := (node_eq_parN b hb j0 v).mpr ⟨hq, rfl⟩
          rw [any_unique_gate _ _ (EG (m := m) a b hb hd j0) ((mem_LT a b hab hb hd _).mpr ⟨j0, Or.inr rfl⟩)
            (by simp [EG, CG.ts, eW, hv])]
          · simp only [EG, CG.cs, List.all_map]
            simp only [wv2, hq, if_true]
            rw [show wv1 bx bm a b v0 (Sum.inl (false, v)) = v0 (Sum.inl (false, v)) from rfl,
              ((hinv.2 v hq).1 false), Bool.false_xor]
            have e : b = a + (b - a) := by omega
            conv_rhs => rw [e, EV_add]
            apply all_congr_mem'
            intro s _
            simp only [Function.comp_apply, cpW, asmg_anc, wv1, embB, s.isLt, and_true]
            rw [if_pos (by simp [parN, nd])]
            simp [parN, nd, j0]
          · intro g hg hw
            rw [mem_LT] at hg
            obtain ⟨j, ⟨t, rfl⟩ | rfl⟩ := hg
            · simp [termG, CG.ts, eW, tW] at hw
            · simp only [EG, CG.ts, List.mem_singleton, eW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
                true_and] at hw
              rw [hv, parN_eq_iff] at hw
              rw [hw]
        · rw [any_no_gate]
          · simp only [wv2, hq, if_false, Bool.xor_false]; try rfl
          · intro g hg hw
            rw [mem_LT] at hg
            obtain ⟨j, ⟨t, rfl⟩ | rfl⟩ := hg
            · simp [termG, CG.ts, eW, tW] at hw
            · simp only [EG, CG.ts, List.mem_singleton, eW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
                true_and, node_eq_parN] at hw
              exact hq hw.1
      · rw [any_no_gate]
        · simp only [Bool.xor_false]; rfl
        · intro g hg hw
          rw [mem_LT] at hg
          obtain ⟨j, ⟨t, rfl⟩ | rfl⟩ := hg <;> simp [termG, EG, CG.ts, eW, lW, tW] at hw
    · by_cases hq : v.1.1.val = b ∧ t.val < 2 ^ (b - a)
      · have hjb := node_bound b v hq.1
        set j0 : Fin (2 ^ (l - b)) := ⟨v.1.2.val, hjb⟩
        set t0 : Fin (2 ^ (b - a)) := ⟨t.val, hq.2⟩
        have hv : v = parN b hb j0 := (node_eq_parN b hb j0 v).mpr ⟨hq.1, rfl⟩
        have ht : t = embB a b hd t0 := by simp [embB, t0, Fin.ext_iff]
        rw [any_unique_gate _ _ (termG (m := m) a b hab hb hd j0 t0)
          ((mem_LT a b hab hb hd _).mpr ⟨j0, Or.inl ⟨t0, rfl⟩⟩) (by simp [termG, CG.ts, tW, hv, ht])]
        · simp only [termG, CG.cs, List.all_cons, List.all_map]
          simp only [wv2, hq, and_self, dif_pos, Tf]
          rw [show wv1 bx bm a b v0 (Sum.inr (Sum.inl (v, t))) = v0 (Sum.inr (Sum.inl (v, t))) from rfl,
            (hinv.2 v hq.1).2.1 t, Bool.false_xor]
          congr 1
          · rw [lW, asmg_anc]
            show v0 _ = _
            rw [(hinv.1 _ (by simp [chdN, nd])).2]
            simp [chdN, nd, j0, t0]
          · apply all_congr_mem'
            intro s _
            simp only [Function.comp_apply, cpW, asmg_anc, wv1, embB, s.isLt, hq.2, and_true]
            rw [if_pos (by simp [parN, nd])]
            simp [parN, nd, j0]
        · intro g hg hw
          rw [mem_LT] at hg
          obtain ⟨j, ⟨t', rfl⟩ | rfl⟩ := hg
          · simp only [termG, CG.ts, List.mem_singleton, tW, ancWg_eq_iff, Sum.inr.injEq, Sum.inl.injEq,
              Prod.mk.injEq] at hw
            rw [hv, parN_eq_iff, ht, embB_eq_iff] at hw
            rw [hw.1, hw.2]
          · simp [EG, CG.ts, eW, tW] at hw
      · rw [any_no_gate]
        · simp only [wv2, hq, dif_neg, not_false_eq_true, Bool.xor_false]; try rfl
        · intro g hg hw
          rw [mem_LT] at hg
          obtain ⟨j, ⟨t', rfl⟩ | rfl⟩ := hg
          · simp only [termG, CG.ts, List.mem_singleton, tW, ancWg_eq_iff, Sum.inr.injEq, Sum.inl.injEq,
              Prod.mk.injEq, node_eq_parN] at hw
            apply hq
            refine ⟨hw.1.1, ?_⟩
            rw [hw.2]; exact t'.isLt
          · simp [EG, CG.ts, eW, tW] at hw
    · rw [any_no_gate]
      · simp only [Bool.xor_false]; rfl
      · intro g hg hw
        rw [mem_LT] at hg
        obtain ⟨j, ⟨t, rfl⟩ | rfl⟩ := hg <;> simp [termG, EG, CG.ts, eW, cpW, tW] at hw

def wv3 (v0 : AncW l β → Bool) : AncW l β → Bool
  | Sum.inr (Sum.inl (v, t)) =>
      if h : v.1.1.val = b ∧ t.val < 2 ^ (b - a) then !Tf bx bm a b v.1.2.val ⟨t.val, h.2⟩
      else wv2 bx bm a b v0 (Sum.inr (Sum.inl (v, t)))
  | q => wv2 bx bm a b v0 q

def wv4 (v0 : AncW l β → Bool) : AncW l β → Bool
  | Sum.inl (true, v) =>
      if v.1.1.val = b then (List.finRange (2 ^ (b - a))).all (fun t => !Tf bx bm a b v.1.2.val t)
      else wv3 bx bm a b v0 (Sum.inl (true, v))
  | q => wv3 bx bm a b v0 q

def wv5 (v0 : AncW l β → Bool) : AncW l β → Bool
  | Sum.inl (true, v) => if v.1.1.val = b then LV bx bm b v.1.2.val else wv4 bx bm a b v0 (Sum.inl (true, v))
  | Sum.inr (Sum.inl (v, t)) =>
      if h : v.1.1.val = b ∧ t.val < 2 ^ (b - a) then Tf bx bm a b v.1.2.val ⟨t.val, h.2⟩
      else wv4 bx bm a b v0 (Sum.inr (Sum.inl (v, t)))
  | q => wv4 bx bm a b v0 q

lemma mem_LX1 (g : CG (RW m l β)) : g ∈ LX1 (m := m) a b hb hd ↔
    ∃ j t, g = CG.x (tW (parN b hb j) (embB a b hd t)) := by
  simp only [LX1, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨j, t, rfl⟩; exact ⟨j, t, rfl⟩
  · rintro ⟨j, t, rfl⟩; exact ⟨j, t, rfl⟩

lemma LX1_eval (x : Fin m → Bool) (bb : Bool) (v0 : AncW l β → Bool) :
    (LX1 (m := m) a b hb hd).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb (wv2 bx bm a b v0)) =
      asmg m (AncW l β) x bb (wv3 bx bm a b v0) := by
  apply fold_asmg _ (LX1_ok a b hb hd)
  · intro g hg w hw
    rw [mem_LX1] at hg
    obtain ⟨j, t, rfl⟩ := hg
    simp only [CG.ts, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩
  · intro q
    rcases q with ⟨bit, v⟩ | ⟨v, t⟩ | ⟨v, s', c'⟩
    · rw [any_no_gate]
      · simp only [Bool.xor_false]; rfl
      · intro g hg hw
        rw [mem_LX1] at hg; obtain ⟨j, t, rfl⟩ := hg
        cases bit <;> simp [CG.ts, eW, lW, tW] at hw
    · by_cases hq : v.1.1.val = b ∧ t.val < 2 ^ (b - a)
      · have hjb := node_bound b v hq.1
        set j0 : Fin (2 ^ (l - b)) := ⟨v.1.2.val, hjb⟩
        set t0 : Fin (2 ^ (b - a)) := ⟨t.val, hq.2⟩
        have hv : v = parN b hb j0 := (node_eq_parN b hb j0 v).mpr ⟨hq.1, rfl⟩
        have ht : t = embB a b hd t0 := by simp [embB, t0, Fin.ext_iff]
        rw [any_unique_gate _ _ (CG.x (tW (parN b hb j0) (embB a b hd t0)))
          ((mem_LX1 a b hb hd _).mpr ⟨j0, t0, rfl⟩) (by simp [CG.ts, tW, hv, ht])]
        · simp only [CG.cs, List.all_nil, Bool.xor_true, wv3, hq, and_self, dif_pos]
          simp only [wv2, hq, and_self, dif_pos]
        · intro g hg hw
          rw [mem_LX1] at hg
          obtain ⟨j, t', rfl⟩ := hg
          simp only [CG.ts, List.mem_singleton, tW, ancWg_eq_iff, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq] at hw
          rw [hv, parN_eq_iff, ht, embB_eq_iff] at hw
          rw [hw.1, hw.2]
      · rw [any_no_gate]
        · simp only [wv3, hq, dif_neg, not_false_eq_true, Bool.xor_false]
        · intro g hg hw
          rw [mem_LX1] at hg
          obtain ⟨j, t', rfl⟩ := hg
          simp only [CG.ts, List.mem_singleton, tW, ancWg_eq_iff, Sum.inr.injEq, Sum.inl.injEq,
            Prod.mk.injEq, node_eq_parN] at hw
          apply hq; refine ⟨hw.1.1, ?_⟩; rw [hw.2]; exact t'.isLt
    · rw [any_no_gate]
      · simp only [Bool.xor_false]; rfl
      · intro g hg hw
        rw [mem_LX1] at hg; obtain ⟨j, t, rfl⟩ := hg
        simp [CG.ts, cpW, tW] at hw

lemma mem_LO (g : CG (RW m l β)) : g ∈ LO (m := m) a b hb hd ↔
    ∃ j, g = CG.gt ((List.finRange (2 ^ (b - a))).map (fun t => tW (parN b hb j) (embB a b hd t)))
      (lW (parN b hb j)) := by
  simp only [LO, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩

lemma LO_eval (x : Fin m → Bool) (bb : Bool) (v0 : AncW l β → Bool) (hinv : invA bx bm a b v0) (hβ : 1 ≤ β) :
    (LO (m := m) a b hb hd).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb (wv3 bx bm a b v0)) =
      asmg m (AncW l β) x bb (wv4 bx bm a b v0) := by
  apply fold_asmg _ (LO_ok a b hb hd hβ)
  · intro g hg w hw
    rw [mem_LO] at hg
    obtain ⟨j, rfl⟩ := hg
    simp only [CG.ts, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩
  · intro q
    rcases q with ⟨bit, v⟩ | ⟨v, t⟩ | ⟨v, s', c'⟩
    · cases bit
      · rw [any_no_gate]
        · simp only [Bool.xor_false]; rfl
        · intro g hg hw
          rw [mem_LO] at hg; obtain ⟨j, rfl⟩ := hg
          simp [CG.ts, eW, lW] at hw
      · by_cases hq : v.1.1.val = b
        · have hjb := node_bound b v hq
          set j0 : Fin (2 ^ (l - b)) := ⟨v.1.2.val, hjb⟩
          have hv : v = parN b hb j0 := (node_eq_parN b hb j0 v).mpr ⟨hq, rfl⟩
          rw [any_unique_gate _ _ _ ((mem_LO a b hb hd _).mpr ⟨j0, rfl⟩) (by simp [CG.ts, lW, hv])]
          · simp only [CG.cs, List.all_map]
            simp only [wv4, hq, if_true]
            rw [show wv3 bx bm a b v0 (Sum.inl (true, v)) = v0 (Sum.inl (true, v)) from rfl,
              ((hinv.2 v hq).1 true), Bool.false_xor]
            apply all_congr_mem'
            intro t _
            simp only [Function.comp_apply, tW, asmg_anc, wv3, embB, t.isLt, and_true]
            rw [dif_pos (by simp [parN, nd])]
            simp [parN, nd, j0]
          · intro g hg hw
            rw [mem_LO] at hg
            obtain ⟨j, rfl⟩ := hg
            simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
              true_and] at hw
            rw [hv, parN_eq_iff] at hw
            rw [hw]
        · rw [any_no_gate]
          · simp only [wv4, hq, if_false, Bool.xor_false]
          · intro g hg hw
            rw [mem_LO] at hg; obtain ⟨j, rfl⟩ := hg
            simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
              true_and, node_eq_parN] at hw
            exact hq hw.1
    · rw [any_no_gate]
      · simp only [Bool.xor_false]; rfl
      · intro g hg hw
        rw [mem_LO] at hg; obtain ⟨j, rfl⟩ := hg
        simp [CG.ts, lW, tW] at hw
    · rw [any_no_gate]
      · simp only [Bool.xor_false]; rfl
      · intro g hg hw
        rw [mem_LO] at hg; obtain ⟨j, rfl⟩ := hg
        simp [CG.ts, lW, cpW] at hw


lemma mem_LX2 (g : CG (RW m l β)) : g ∈ LX2 (m := m) a b hb hd ↔
    ∃ j, g = CG.x (lW (parN b hb j)) ∨ ∃ t, g = CG.x (tW (parN b hb j) (embB a b hd t)) := by
  simp only [LX2, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨j, rfl | ⟨t, rfl⟩⟩
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr ⟨t, rfl⟩⟩
  · rintro ⟨j, rfl | ⟨t, rfl⟩⟩
    · exact ⟨j, Or.inl rfl⟩
    · exact ⟨j, Or.inr ⟨t, rfl⟩⟩

lemma any_not_all_not {α : Type} (L : List α) (f : α → Bool) : L.any f = !(L.all fun t => !f t) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.any_cons, List.all_cons, ih]; cases f a <;> simp

include hab in
lemma LX2_eval (x : Fin m → Bool) (bb : Bool) (v0 : AncW l β → Bool) :
    (LX2 (m := m) a b hb hd).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb (wv4 bx bm a b v0)) =
      asmg m (AncW l β) x bb (wv5 bx bm a b v0) := by
  apply fold_asmg _ (LX2_ok a b hb hd)
  · intro g hg w hw
    rw [mem_LX2] at hg
    obtain ⟨j, rfl | ⟨t, rfl⟩⟩ := hg <;>
      simp only [CG.ts, List.mem_singleton] at hw <;> subst hw <;> exact ⟨_, rfl⟩
  · intro q
    rcases q with ⟨bit, v⟩ | ⟨v, t⟩ | ⟨v, s', c'⟩
    · cases bit
      · rw [any_no_gate]
        · simp only [Bool.xor_false]; rfl
        · intro g hg hw
          rw [mem_LX2] at hg; obtain ⟨j, rfl | ⟨t, rfl⟩⟩ := hg <;> simp [CG.ts, eW, lW, tW] at hw
      · by_cases hq : v.1.1.val = b
        · have hjb := node_bound b v hq
          set j0 : Fin (2 ^ (l - b)) := ⟨v.1.2.val, hjb⟩
          have hv : v = parN b hb j0 := (node_eq_parN b hb j0 v).mpr ⟨hq, rfl⟩
          rw [any_unique_gate _ _ (CG.x (lW (parN b hb j0))) ((mem_LX2 a b hb hd _).mpr ⟨j0, Or.inl rfl⟩)
            (by simp [CG.ts, lW, hv])]
          · simp only [CG.cs, List.all_nil, Bool.xor_true, wv5, hq, if_true, wv4]
            have e : b = a + (b - a) := by omega
            conv_rhs => rw [e, LV_add]
            rw [any_not_all_not]
            congr 1
            all_goals (apply all_congr_mem'; intro t _; simp [Tf])
          · intro g hg hw
            rw [mem_LX2] at hg
            obtain ⟨j, rfl | ⟨t, rfl⟩⟩ := hg
            · simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
                true_and] at hw
              rw [hv, parN_eq_iff] at hw
              rw [hw]
            · simp [CG.ts, lW, tW] at hw
        · rw [any_no_gate]
          · simp only [wv5, hq, if_false, Bool.xor_false]
          · intro g hg hw
            rw [mem_LX2] at hg; obtain ⟨j, rfl | ⟨t, rfl⟩⟩ := hg
            · simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
                true_and, node_eq_parN] at hw
              exact hq hw.1
            · simp [CG.ts, lW, tW] at hw
    · by_cases hq : v.1.1.val = b ∧ t.val < 2 ^ (b - a)
      · have hjb := node_bound b v hq.1
        set j0 : Fin (2 ^ (l - b)) := ⟨v.1.2.val, hjb⟩
        set t0 : Fin (2 ^ (b - a)) := ⟨t.val, hq.2⟩
        have hv : v = parN b hb j0 := (node_eq_parN b hb j0 v).mpr ⟨hq.1, rfl⟩
        have ht : t = embB a b hd t0 := by simp [embB, t0, Fin.ext_iff]
        rw [any_unique_gate _ _ (CG.x (tW (parN b hb j0) (embB a b hd t0)))
          ((mem_LX2 a b hb hd _).mpr ⟨j0, Or.inr ⟨t0, rfl⟩⟩) (by simp [CG.ts, tW, hv, ht])]
        · simp only [CG.cs, List.all_nil, Bool.xor_true, wv5, hq, and_self, dif_pos]
          simp only [wv4, wv3, hq, and_self, dif_pos, Bool.not_not]
        · intro g hg hw
          rw [mem_LX2] at hg
          obtain ⟨j, rfl | ⟨t', rfl⟩⟩ := hg
          · simp [CG.ts, lW, tW] at hw
          · simp only [CG.ts, List.mem_singleton, tW, ancWg_eq_iff, Sum.inr.injEq, Sum.inl.injEq,
              Prod.mk.injEq] at hw
            rw [hv, parN_eq_iff, ht, embB_eq_iff] at hw
            rw [hw.1, hw.2]
      · rw [any_no_gate]
        · simp only [wv5, hq, dif_neg, not_false_eq_true, Bool.xor_false]
        · intro g hg hw
          rw [mem_LX2] at hg
          obtain ⟨j, rfl | ⟨t', rfl⟩⟩ := hg
          · simp [CG.ts, lW, tW] at hw
          · simp only [CG.ts, List.mem_singleton, tW, ancWg_eq_iff, Sum.inr.injEq, Sum.inl.injEq,
              Prod.mk.injEq, node_eq_parN] at hw
            apply hq; refine ⟨hw.1.1, ?_⟩; rw [hw.2]; exact t'.isLt
    · rw [any_no_gate]
      · simp only [Bool.xor_false]; rfl
      · intro g hg hw
        rw [mem_LX2] at hg; obtain ⟨j, rfl | ⟨t, rfl⟩⟩ := hg <;> simp [CG.ts, lW, cpW, tW] at hw

/-- one super-level step -/
lemma step_eval (x : Fin m → Bool) (bb : Bool) (v0 : AncW l β → Bool) (hinv : invA bx bm a b v0)
    (hβ : 1 ≤ β) :
    CG.evalC (stepL (m := m) a b hab hb hd) (asmg m (AncW l β) x bb v0) =
      asmg m (AncW l β) x bb (wv5 bx bm a b v0) := by
  show (LX2 (m := m) a b hb hd).foldl _ ((LO (m := m) a b hb hd).foldl _ ((LX1 (m := m) a b hb hd).foldl _
    ((LT (m := m) a b hab hb hd).foldl _ ((LF (m := m) a b hab hb hd).foldl _ _)))) = _
  rw [LF_eval bx bm a b hab hb hd x bb v0 hinv hβ, LT_eval bx bm a b hab hb hd x bb v0 hinv hβ,
    LX1_eval bx bm a b hb hd x bb v0, LO_eval bx bm a b hb hd x bb v0 hinv hβ, LX2_eval bx bm a b hab hb hd x bb v0]

lemma wv5_E (v0 : AncW l β → Bool) (v : Node l) (hv : v.1.1.val = b) :
    wv5 bx bm a b v0 (Sum.inl (false, v)) = EV bx bm b v.1.2.val := by
  simp [wv5, wv4, wv3, wv2, hv]

lemma wv5_L (v0 : AncW l β → Bool) (v : Node l) (hv : v.1.1.val = b) :
    wv5 bx bm a b v0 (Sum.inl (true, v)) = LV bx bm b v.1.2.val := by
  simp [wv5, hv]

lemma wv5_off (v0 : AncW l β → Bool) (q : AncW l β)
    (hq : ∀ bit v, q = Sum.inl (bit, v) → v.1.1.val ≠ b)
    (ht : ∀ v t, q = Sum.inr (Sum.inl (v, t)) → v.1.1.val ≠ b)
    (hc : ∀ v s c, q = Sum.inr (Sum.inr (v, s, c)) → v.1.1.val ≠ b) :
    wv5 bx bm a b v0 q = v0 q := by
  rcases q with ⟨bit, v⟩ | ⟨v, t⟩ | ⟨v, s, c⟩
  · have := hq bit v rfl
    cases bit <;> simp [wv5, wv4, wv3, wv2, wv1, this]
  · have := ht v t rfl
    simp [wv5, wv4, wv3, wv2, wv1, this]
  · have := hc v s c rfl
    simp [wv5, wv4, wv3, wv2, wv1, this]

end wevalstep

end L3

namespace L3

section wleaf

variable {m l β : ℕ} (hml : m ≤ 2 ^ l) (M : ℕ)

noncomputable def LAw : List (CG (RW m l β)) :=
  (List.finRange m).map (fun j => CG.cx (inWg m (AncW l β) j) (eW (lfi m l hml j)))

noncomputable def LBw : List (CG (RW m l β)) :=
  (List.finRange m).flatMap (fun j =>
    if M.testBit j.val then [CG.cx (inWg m (AncW l β) j) (lW (lfi m l hml j))] else [])

noncomputable def LCw : List (CG (RW m l β)) :=
  (List.finRange (2 ^ l)).map (fun j =>
    CG.x (ancWg m (AncW l β) (Sum.inl (M.testBit j.val, lf l j))))

lemma LAw_ok : CG.LayerOK (2 ^ β) (2 ^ β) (LAw (β := β) hml) := by
  constructor
  · intro g hg
    simp only [LAw, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    show inWg m (AncW l β) j ≠ eW (lfi m l hml j)
    simp [eW]
  · apply pw_mapF; intro j j' hjj
    apply disj_of; intro w h1 h2
    simp only [CG.cs, CG.ts, List.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all [eW, lfi, Fin.val_inj]

lemma LBw_ok : CG.LayerOK (2 ^ β) (2 ^ β) (LBw (β := β) hml M) := by
  constructor
  · intro g hg
    simp only [LBw, List.mem_flatMap, List.mem_finRange, true_and] at hg
    obtain ⟨j, hj⟩ := hg
    split_ifs at hj
    · simp only [List.mem_singleton] at hj; subst hj
      show inWg m (AncW l β) j ≠ lW (lfi m l hml j)
      simp [lW]
    · simp at hj
  · apply pw_flat
    · intro j; split_ifs <;> simp
    · intro j j' hjj g hg g' hg'
      split_ifs at hg hg' <;> simp only [List.mem_singleton, List.not_mem_nil] at hg hg'
      subst hg; subst hg'
      apply disj_of; intro w h1 h2
      simp only [CG.cs, CG.ts, List.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> simp_all [lW, lfi, Fin.val_inj]

lemma LCw_ok : CG.LayerOK (2 ^ β) (2 ^ β) (LCw (m := m) (l := l) (β := β) M) := by
  constructor
  · intro g hg
    simp only [LCw, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    trivial
  · apply pw_mapF; intro j j' hjj
    apply disj_of; intro w h1 h2
    simp only [CG.cs, CG.ts, List.mem_singleton, List.not_mem_nil, false_or] at h1 h2
    subst h1
    simp only [ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq, lf, nd_eq_iff, true_and] at h2
    exact hjj (Fin.ext h2.2)

/-- the leaf summaries -/
def vLeaf (x : Fin m → Bool) : AncW l β → Bool
  | Sum.inl (bit, v) => if v.1.1.val = 0 then
      (if bit then LV (bx x) M.testBit 0 v.1.2.val else EV (bx x) M.testBit 0 v.1.2.val) else false
  | _ => false

lemma leaf_evalW (x : Fin m → Bool) (bb : Bool) :
    CG.evalC [LAw (β := β) hml, LBw (β := β) hml M, LCw (m := m) (l := l) (β := β) M]
      (asmg m (AncW l β) x bb (fun _ => false)) = asmg m (AncW l β) x bb (vLeaf M x) := by
  show (LCw M).foldl _ ((LBw hml M).foldl _ ((LAw hml).foldl _ _)) = _
  -- after LA: E(leaf j) = x j
  have h1 : (LAw (β := β) hml).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb (fun _ => false)) =
      asmg m (AncW l β) x bb (fun q => match q with
        | Sum.inl (false, v) => if v.1.1.val = 0 then bx x v.1.2.val else false
        | _ => false) := by
    apply fold_asmg _ (LAw_ok hml)
    · intro g hg w hw
      simp only [LAw, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨j, rfl⟩ := hg
      simp only [CG.ts, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩
    · intro q
      rcases q with ⟨bit, v⟩ | q
      · by_cases hq : bit = false ∧ v.1.1.val = 0 ∧ v.1.2.val < m
        · obtain ⟨rfl, hr, hjm⟩ := hq
          rw [any_unique_gate _ _ (CG.cx (inWg m (AncW l β) ⟨v.1.2.val, hjm⟩) (eW (lfi m l hml ⟨v.1.2.val, hjm⟩)))
            (by simp only [LAw, List.mem_map, List.mem_finRange, true_and]; exact ⟨_, rfl⟩)]
          · simp [CG.cs, asmg_in, bx, hr, hjm]
          · simp only [CG.ts, List.mem_singleton, eW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq, true_and]
            rcases v with ⟨⟨r, jj⟩, hv⟩
            simp only [lfi, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
            constructor <;> simp_all
          · intro g hg hw
            simp only [LAw, List.mem_map, List.mem_finRange, true_and] at hg
            obtain ⟨j, rfl⟩ := hg
            simp only [CG.ts, List.mem_singleton, eW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq, true_and] at hw
            rcases v with ⟨⟨r, jj⟩, hv⟩
            simp only [lfi, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hw
            have : j = ⟨_, hjm⟩ := Fin.ext (by simp [hw.2])
            rw [this]
        · rw [any_no_gate]
          · simp only [Bool.xor_false]
            cases bit
            · simp only
              split_ifs with h0
              · have : ¬ v.1.2.val < m := fun h => hq ⟨rfl, h0, h⟩
                simp [bx, this]
              · rfl
            · rfl
          · intro g hg hw
            simp only [LAw, List.mem_map, List.mem_finRange, true_and] at hg
            obtain ⟨j, rfl⟩ := hg
            simp only [CG.ts, List.mem_singleton, eW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq] at hw
            rcases v with ⟨⟨r, jj⟩, hv⟩
            simp only [lfi, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hw
            obtain ⟨h1, h2, h3⟩ := hw
            exact hq ⟨h1, h2, by simp only; rw [h3]; exact j.isLt⟩
      · rw [any_no_gate]
        · rfl
        · intro g hg hw
          simp only [LAw, List.mem_map, List.mem_finRange, true_and] at hg
          obtain ⟨j, rfl⟩ := hg
          simp [CG.ts, eW] at hw
  rw [h1]
  -- after LB: L(leaf j) = x j ∧ M_j
  have h2 : (LBw (β := β) hml M).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb (fun q => match q with
        | Sum.inl (false, v) => if v.1.1.val = 0 then bx x v.1.2.val else false
        | _ => false)) =
      asmg m (AncW l β) x bb (fun q => match q with
        | Sum.inl (false, v) => if v.1.1.val = 0 then bx x v.1.2.val else false
        | Sum.inl (true, v) => if v.1.1.val = 0 then (bx x v.1.2.val && M.testBit v.1.2.val) else false
        | _ => false) := by
    apply fold_asmg _ (LBw_ok hml M)
    · intro g hg w hw
      simp only [LBw, List.mem_flatMap, List.mem_finRange, true_and] at hg
      obtain ⟨j, hj⟩ := hg
      split_ifs at hj
      · simp only [List.mem_singleton] at hj; subst hj
        simp only [CG.ts, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩
      · simp at hj
    · intro q
      rcases q with ⟨bit, v⟩ | q
      · by_cases hq : bit = true ∧ v.1.1.val = 0 ∧ v.1.2.val < m ∧ M.testBit v.1.2.val = true
        · obtain ⟨rfl, hr, hjm, hM⟩ := hq
          rw [any_unique_gate _ _ (CG.cx (inWg m (AncW l β) ⟨v.1.2.val, hjm⟩) (lW (lfi m l hml ⟨v.1.2.val, hjm⟩)))
            (by
              simp only [LBw, List.mem_flatMap, List.mem_finRange, true_and]
              exact ⟨⟨v.1.2.val, hjm⟩, by simp [hM]⟩)]
          · simp [CG.cs, asmg_in, bx, hr, hjm, hM]
          · simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq, true_and]
            rcases v with ⟨⟨r, jj⟩, hv⟩
            simp only [lfi, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
            constructor <;> simp_all
          · intro g hg hw
            simp only [LBw, List.mem_flatMap, List.mem_finRange, true_and] at hg
            obtain ⟨j, hj⟩ := hg
            split_ifs at hj
            · simp only [List.mem_singleton] at hj; subst hj
              simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq,
                true_and] at hw
              rcases v with ⟨⟨r, jj⟩, hv⟩
              simp only [lfi, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hw
              have : j = ⟨_, hjm⟩ := Fin.ext (by simp [hw.2])
              rw [this]
            · simp at hj
        · rw [any_no_gate]
          · simp only [Bool.xor_false]
            cases bit
            · rfl
            · simp only
              split_ifs with h0
              · by_cases hjm : v.1.2.val < m
                · have : M.testBit v.1.2.val = false := by
                    by_contra hc; exact hq ⟨rfl, h0, hjm, by simpa using hc⟩
                  simp [this]
                · simp [bx, hjm]
              · rfl
          · intro g hg hw
            simp only [LBw, List.mem_flatMap, List.mem_finRange, true_and] at hg
            obtain ⟨j, hj⟩ := hg
            split_ifs at hj with hMj
            · simp only [List.mem_singleton] at hj; subst hj
              simp only [CG.ts, List.mem_singleton, lW, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq] at hw
              rcases v with ⟨⟨r, jj⟩, hv⟩
              simp only [lfi, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hw
              obtain ⟨h1, h2, h3⟩ := hw
              exact hq ⟨h1, h2, by simp only; rw [h3]; exact j.isLt, by simp only; rw [h3]; exact hMj⟩
            · simp at hj
      · rw [any_no_gate]
        · rfl
        · intro g hg hw
          simp only [LBw, List.mem_flatMap, List.mem_finRange, true_and] at hg
          obtain ⟨j, hj⟩ := hg
          split_ifs at hj
          · simp only [List.mem_singleton] at hj; subst hj; simp [CG.ts, lW] at hw
          · simp at hj
  rw [h2]
  -- after LC
  apply fold_asmg _ (LCw_ok M)
  · intro g hg w hw
    simp only [LCw, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨j, rfl⟩ := hg
    simp only [CG.ts, List.mem_singleton] at hw; subst hw; exact ⟨_, rfl⟩
  · intro q
    rcases q with ⟨bit, v⟩ | q
    · by_cases hq : bit = M.testBit v.1.2.val ∧ v.1.1.val = 0
      · obtain ⟨hbit, hr⟩ := hq
        rw [any_unique_gate _ _ (CG.x (ancWg m (AncW l β) (Sum.inl (M.testBit v.1.2.val, lf l v.1.2))))
          (by simp only [LCw, List.mem_map, List.mem_finRange, true_and]; exact ⟨v.1.2, rfl⟩)]
        · simp only [CG.cs, List.all_nil, vLeaf, hr, if_true, EV_zero, LV_zero]
          subst hbit
          cases hM : M.testBit v.1.2.val <;> cases hb : bx x v.1.2.val <;> simp [hr, hM, hb]
        · simp only [CG.ts, List.mem_singleton, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq]
          refine ⟨hbit, ?_⟩
          rcases v with ⟨⟨r, jj⟩, hv⟩
          simp only [lf, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff]
          constructor <;> simp_all
        · intro g hg hw
          simp only [LCw, List.mem_map, List.mem_finRange, true_and] at hg
          obtain ⟨j, rfl⟩ := hg
          simp only [CG.ts, List.mem_singleton, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq] at hw
          rcases v with ⟨⟨r, jj⟩, hv⟩
          simp only [lf, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hw
          have : j = jj := Fin.ext (by simp [hw.2.2])
          subst this; rfl
      · rw [any_no_gate]
        · simp only [Bool.xor_false, vLeaf]
          by_cases hr : v.1.1.val = 0
          · have hb : bit ≠ M.testBit v.1.2.val := fun h => hq ⟨h, hr⟩
            simp only [hr, if_true, EV_zero, LV_zero]
            cases bit <;> cases hM : M.testBit v.1.2.val <;> simp_all
          · cases bit <;> simp [hr]
        · intro g hg hw
          simp only [LCw, List.mem_map, List.mem_finRange, true_and] at hg
          obtain ⟨j, rfl⟩ := hg
          simp only [CG.ts, List.mem_singleton, ancWg_eq_iff, Sum.inl.injEq, Prod.mk.injEq] at hw
          rcases v with ⟨⟨r, jj⟩, hv⟩
          simp only [lf, nd, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff] at hw
          apply hq
          obtain ⟨h1, h2, h3⟩ := hw
          refine ⟨?_, h2.symm ▸ rfl⟩
          rw [h1]; congr 1; simp [h3]
    · rw [any_no_gate]
      · rfl
      · intro g hg hw
        simp only [LCw, List.mem_map, List.mem_finRange, true_and] at hg
        obtain ⟨j, rfl⟩ := hg
        simp [CG.ts] at hw

end wleaf

end L3

namespace L3

section wtot

variable {m l β : ℕ}

def nSteps (l β : ℕ) : ℕ := (l + β - 1) / β

lemma step_lt (hβ : 1 ≤ β) (i : ℕ) (hi : i < nSteps l β) : i * β < l := by
  unfold nSteps at hi
  have h1 : (i + 1) * β ≤ l + β - 1 := (Nat.le_div_iff_mul_le (by omega)).mp hi
  rw [add_mul, one_mul] at h1
  omega

lemma steps_cover (hβ : 1 ≤ β) : l ≤ nSteps l β * β := by
  unfold nSteps
  have h := Nat.div_add_mod (l + β - 1) β
  have h2 := Nat.mod_lt (l + β - 1) (show 0 < β by omega)
  rw [mul_comm] at h
  omega

def bS (l β i : ℕ) : ℕ := min ((i + 1) * β) l

lemma bS_gt (hβ : 1 ≤ β) (i : ℕ) (hi : i < nSteps l β) : i * β < bS l β i := by
  unfold bS
  have := step_lt hβ i hi
  rw [lt_min_iff]; constructor
  · rw [add_mul, one_mul]; omega
  · exact this

lemma bS_le (i : ℕ) : bS l β i ≤ l := min_le_right _ _

lemma bS_d (i : ℕ) : bS l β i ≤ i * β + β := by
  unfold bS; rw [add_mul, one_mul]; exact min_le_left _ _

variable (hml : m ≤ 2 ^ l) (M : ℕ) (hβ : 1 ≤ β)

noncomputable def stepI (i : Fin (nSteps l β)) : List (List (CG (RW m l β))) :=
  stepL (i.val * β) (bS l β i.val) (bS_gt hβ i.val i.isLt) (bS_le i.val) (bS_d i.val)

noncomputable def STEPS : List (List (CG (RW m l β))) :=
  (List.finRange (nSteps l β)).flatMap (stepI (m := m) hβ)

/-- the level reached after `k` steps -/
def lvA (l β k : ℕ) : ℕ := min (k * β) l

def invS (bx bm : ℕ → Bool) (k : ℕ) (V : AncW l β → Bool) : Prop :=
  (∀ v : Node l, v.1.1.val = lvA l β k → V (Sum.inl (false, v)) = EV bx bm (lvA l β k) v.1.2.val ∧
    V (Sum.inl (true, v)) = LV bx bm (lvA l β k) v.1.2.val) ∧
  (∀ v : Node l, lvA l β k < v.1.1.val → (∀ bit, V (Sum.inl (bit, v)) = false) ∧
    (∀ t, V (Sum.inr (Sum.inl (v, t))) = false) ∧ (∀ s c, V (Sum.inr (Sum.inr (v, s, c))) = false))

lemma steps_chain (x : Fin m → Bool) (V0 : AncW l β → Bool)
    (h0 : invS (bx x) M.testBit 0 V0) :
    ∀ k, k ≤ nSteps l β → ∃ V, (∀ bb, CG.evalC (((List.finRange (nSteps l β)).take k).flatMap (stepI (m := m) hβ))
      (asmg m (AncW l β) x bb V0) = asmg m (AncW l β) x bb V) ∧ invS (bx x) M.testBit k V := by
  intro k
  induction k with
  | zero => intro _; exact ⟨V0, fun _ => rfl, h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨V, hV, hinv⟩ := ih (by omega)
    have hkl : k < nSteps l β := hk
    have hget : (List.finRange (nSteps l β))[k]? = some ⟨k, hkl⟩ := by
      rw [List.getElem?_eq_getElem (by simpa using hkl)]; simp
    have hlt := step_lt hβ k hkl
    have hA : lvA l β k = k * β := by unfold lvA; exact min_eq_left hlt.le
    have hb := bS_gt hβ k hkl
    have hinvA : invA (bx x) M.testBit (k * β) (bS l β k) V := by
      refine ⟨fun v hv => ?_, fun v hv => ?_⟩
      · rw [← hA] at hv ⊢; exact hinv.1 v hv
      · exact hinv.2 v (by rw [hA]; omega)
    refine ⟨wv5 (bx x) M.testBit (k * β) (bS l β k) V, ?_, ?_, ?_⟩
    · intro bb
      rw [List.take_succ, hget, List.flatMap_append, CG.evalC_append, hV]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact step_eval (bx x) M.testBit (k * β) (bS l β k) hb (bS_le k) (bS_d k) x bb V hinvA hβ
    · intro v hv
      have hv' : v.1.1.val = bS l β k := by rw [hv]; rfl
      rw [show lvA l β (k + 1) = bS l β k from rfl]
      exact ⟨wv5_E _ _ _ _ V v hv', wv5_L _ _ _ _ V v hv'⟩
    · intro v hv
      have hv' : bS l β k < v.1.1.val := hv
      have hne : v.1.1.val ≠ bS l β k := by omega
      have hold := hinv.2 v (by rw [hA]; omega)
      refine ⟨fun bit => ?_, fun t => ?_, fun s c => ?_⟩
      · have e1 : ∀ bit' (v' : Node l), (Sum.inl (bit, v) : AncW l β) = Sum.inl (bit', v') →
            v'.1.1.val ≠ bS l β k := by
          intro bit' v' h
          simp only [Sum.inl.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact hne
        rw [wv5_off _ _ _ _ V _ e1 (by intro v' t h; simp at h) (by intro v' s c h; simp at h)]
        exact hold.1 bit
      · have e2 : ∀ (v' : Node l) t', (Sum.inr (Sum.inl (v, t)) : AncW l β) = Sum.inr (Sum.inl (v', t')) →
            v'.1.1.val ≠ bS l β k := by
          intro v' t' h
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact hne
        rw [wv5_off _ _ _ _ V _ (by intro bit' v' h; simp at h) e2 (by intro v' s c h; simp at h)]
        exact hold.2.1 t
      · have e3 : ∀ (v' : Node l) s' c', (Sum.inr (Sum.inr (v, s, c)) : AncW l β) = Sum.inr (Sum.inr (v', s', c')) →
            v'.1.1.val ≠ bS l β k := by
          intro v' s' c' h
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact hne
        rw [wv5_off _ _ _ _ V _ (by intro bit' v' h; simp at h) (by intro v' t h; simp at h) e3]
        exact hold.2.2 s c

end wtot

end L3

namespace L3

section wtot2

variable {m l β : ℕ} (hml : m ≤ 2 ^ l) (M : ℕ) (hβ : 1 ≤ β)

noncomputable def FWDW : List (List (CG (RW m l β))) :=
  [LAw (β := β) hml, LBw (β := β) hml M, LCw (m := m) (l := l) (β := β) M] ++ STEPS (m := m) hβ

noncomputable def OUTW : List (CG (RW m l β)) := [CG.cx (lW (root l)) (outWg m (AncW l β))]

noncomputable def TOTW : List (List (CG (RW m l β))) :=
  FWDW hml M hβ ++ [OUTW] ++ (FWDW hml M hβ).reverse

lemma OUTW_ok : CG.LayerOK (2 ^ β) (2 ^ β) (OUTW (m := m) (l := l) (β := β)) := by
  constructor
  · intro g hg
    simp only [OUTW, List.mem_singleton] at hg; subst hg
    show lW (root l) ≠ outWg m (AncW l β)
    simp [lW]
  · simp [OUTW]

lemma FWDW_ok : ∀ gs ∈ FWDW (β := β) hml M hβ, CG.LayerOK (2 ^ β) (2 ^ β) gs := by
  intro gs hgs
  simp only [FWDW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with (rfl | rfl | rfl) | h
  · exact LAw_ok hml
  · exact LBw_ok hml M
  · exact LCw_ok M
  · simp only [STEPS, List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨i, hi⟩ := h
    exact stepL_ok _ _ _ _ _ hβ gs hi

lemma TOTW_ok : ∀ gs ∈ TOTW (β := β) hml M hβ, CG.LayerOK (2 ^ β) (2 ^ β) gs := by
  intro gs hgs
  simp only [TOTW, List.mem_append, List.mem_reverse, List.mem_singleton] at hgs
  rcases hgs with (h | rfl) | h
  · exact FWDW_ok hml M hβ gs h
  · exact OUTW_ok
  · exact FWDW_ok hml M hβ gs h

include hml in
lemma LV_root (hM : M < 2 ^ (2 ^ l)) (x : Fin m → Bool) : LV (bx x) M.testBit l 0 = thresh m M x := by
  simp only [LV, thresh]
  rw [blk_root, blk_root]
  have hx : ∑ t ∈ Finset.range (2 ^ l), 2 ^ t * bv (bx x t) = intVal x := by
    unfold bx; exact sum_bits m l hml x
  rw [hx, sum_testBit M _ hM]

lemma vLeaf_inv (x : Fin m → Bool) : invS (bx x) M.testBit 0 (vLeaf (l := l) (β := β) M x) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have hv0 : v.1.1.val = 0 := by rw [hv]; simp [lvA]
    simp [vLeaf, hv0, lvA]
  · have hv0 : v.1.1.val ≠ 0 := by simp [lvA] at hv; omega
    refine ⟨fun bit => ?_, fun t => rfl, fun s c => rfl⟩
    simp [vLeaf, hv0]

lemma fwdW_eval (x : Fin m → Bool) : ∃ V : AncW l β → Bool,
    (∀ bb, CG.evalC (FWDW (β := β) hml M hβ) (asmg m (AncW l β) x bb (fun _ => false)) =
      asmg m (AncW l β) x bb V) ∧ V (Sum.inl (true, root l)) = LV (bx x) M.testBit l 0 := by
  obtain ⟨V, hV, hinv⟩ := steps_chain M hβ x (vLeaf M x) (vLeaf_inv M x) (nSteps l β) le_rfl
  refine ⟨V, fun bb => ?_, ?_⟩
  · unfold FWDW
    rw [CG.evalC_append, leaf_evalW hml M x bb]
    have := hV bb
    rwa [List.take_of_length_le (by simp)] at this
  · have hlv : lvA l β (nSteps l β) = l := by
      unfold lvA; exact min_eq_right (steps_cover hβ)
    have hroot : (root l).1.1.val = lvA l β (nSteps l β) := by rw [hlv]; rfl
    have := (hinv.1 (root l) hroot).2
    rw [this, hlv]; rfl

lemma OUTW_eval (x : Fin m → Bool) (bb : Bool) (V : AncW l β → Bool) :
    CG.evalC [OUTW (m := m) (l := l) (β := β)] (asmg m (AncW l β) x bb V) =
      asmg m (AncW l β) x (xor bb (V (Sum.inl (true, root l)))) V := by
  show (OUTW (m := m) (l := l) (β := β)).foldl (fun z g => g.fn z) (asmg m (AncW l β) x bb V) = _
  apply stateg_eq
  · intro j
    rw [CG.fold_layerC _ OUTW_ok, asmg_in, any_no_gate _ _ (by simp [OUTW, CG.ts])]
    simp
  · rw [CG.fold_layerC _ OUTW_ok, asmg_out]
    simp [OUTW, CG.ts, CG.cs, lW, asmg_anc]
  · intro q
    rw [CG.fold_layerC _ OUTW_ok, asmg_anc, any_no_gate _ _ (by simp [OUTW, CG.ts])]
    simp

lemma TOTW_act (hM : M < 2 ^ (2 ^ l)) (x : Fin m → Bool) (bb : Bool) :
    CG.evalC (TOTW (β := β) hml M hβ) (asmg m (AncW l β) x bb (fun _ => false)) =
      asmg m (AncW l β) x (xor bb (thresh m M x)) (fun _ => false) := by
  obtain ⟨V, hV, hroot⟩ := fwdW_eval hml M hβ x
  unfold TOTW
  rw [CG.evalC_append, CG.evalC_append, hV, OUTW_eval, hroot, LV_root hml M hM,
    ← hV (xor bb (thresh m M x))]
  exact CG.evalC_reverse _ (FWDW_ok hml M hβ) _

end wtot2

end L3

namespace L3

namespace CG

section relabelC

variable {n N : ℕ} (φ : Fin n → Fin N)

def map : CG n → CG N
  | x t => x (φ t)
  | cx c t => cx (φ c) (φ t)
  | fo c ts => fo (φ c) (ts.map φ)
  | gt cs t => gt (cs.map φ) (φ t)

variable {φ}

lemma map_ts (g : CG n) : (g.map φ).ts = g.ts.map φ := by cases g <;> rfl
lemma map_cs (g : CG n) : (g.map φ).cs = g.cs.map φ := by cases g <;> rfl

lemma map_valid {wF wT : ℕ} (hφ : Function.Injective φ) (g : CG n) (hg : g.Valid wF wT) :
    (g.map φ).Valid wF wT := by
  cases g with
  | x t => trivial
  | cx c t => exact fun h => hg (hφ h)
  | fo c ts =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    refine ⟨h1.map hφ, ?_, by simpa using h3, by simpa using h4⟩
    rw [List.mem_map]; rintro ⟨a, ha, he⟩; exact h2 (hφ he ▸ ha)
  | gt cs t =>
    obtain ⟨h1, h2, h3, h4⟩ := hg
    refine ⟨h1.map hφ, ?_, by simpa using h3, by simpa using h4⟩
    rw [List.mem_map]; rintro ⟨a, ha, he⟩; exact h2 (hφ he ▸ ha)

lemma map_wires (hφ : Function.Injective φ) (g : CG n) : (g.map φ).wires = φ '' g.wires := by
  ext w
  simp only [wires, map_ts, map_cs, Set.mem_setOf_eq, Set.mem_image, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩

lemma map_fn_comp (hφ : Function.Injective φ) (g : CG n) (z : Qubits N) :
    (g.map φ).fn z ∘ φ = g.fn (z ∘ φ) := by
  funext w
  simp only [Function.comp_apply, fn, map_ts, map_cs, List.all_map]
  have hm : φ w ∈ g.ts.map φ ↔ w ∈ g.ts := by
    rw [List.mem_map]; constructor
    · rintro ⟨a, ha, he⟩; exact hφ he ▸ ha
    · intro h; exact ⟨w, h, rfl⟩
  by_cases h : w ∈ g.ts
  · rw [if_pos (hm.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hm.mp h')), if_neg h]

lemma map_fn_off (g : CG n) (z : Qubits N) (w : Fin N) (hw : w ∉ Set.range φ) : (g.map φ).fn z w = z w := by
  apply fn_off
  rw [map_ts, List.mem_map]
  rintro ⟨a, _, rfl⟩; exact hw ⟨a, rfl⟩

lemma layerOK_map {wF wT : ℕ} (hφ : Function.Injective φ) (gs : List (CG n)) (h : LayerOK wF wT gs) :
    LayerOK wF wT (gs.map (map φ)) := by
  constructor
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact map_valid hφ g' (h.1 g' hg')
  · rw [List.pairwise_map]
    refine h.2.imp ?_
    intro a b hab
    rw [map_wires hφ, map_wires hφ]
    exact (Set.disjoint_image_iff hφ).mpr hab

def mapLC (ls : List (List (CG n))) : List (List (CG N)) := ls.map (fun gs => gs.map (map φ))

lemma evalC_map_comp (hφ : Function.Injective φ) (ls : List (List (CG n))) (z : Qubits N) :
    evalC (mapLC (φ := φ) ls) z ∘ φ = evalC ls (z ∘ φ) := by
  induction ls generalizing z with
  | nil => rfl
  | cons gs ls ih =>
    have h1 : evalC (mapLC (φ := φ) (gs :: ls)) z =
        evalC (mapLC (φ := φ) ls) ((gs.map (map φ)).foldl (fun z g => g.fn z) z) := rfl
    have h2 : evalC (gs :: ls) (z ∘ φ) = evalC ls (gs.foldl (fun z g => g.fn z) (z ∘ φ)) := rfl
    rw [h1, h2, ih]
    congr 1
    clear h1 h2 ih
    induction gs generalizing z with
    | nil => rfl
    | cons g gs ih2 =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih2, map_fn_comp hφ]

lemma evalC_map_off (ls : List (List (CG n))) (z : Qubits N) (w : Fin N) (hw : w ∉ Set.range φ) :
    evalC (mapLC (φ := φ) ls) z w = z w := by
  apply evalC_untouched
  intro gs hgs g hg hwg
  simp only [mapLC, List.mem_map] at hgs
  obtain ⟨gs', _, rfl⟩ := hgs
  obtain ⟨g', _, rfl⟩ := List.mem_map.mp hg
  rw [map_ts, List.mem_map] at hwg
  obtain ⟨u, _, hu⟩ := hwg
  exact hw ⟨u, hu⟩

lemma mapLC_ok {wF wT : ℕ} (hφ : Function.Injective φ) (ls : List (List (CG n)))
    (h : ∀ gs ∈ ls, LayerOK wF wT gs) : ∀ gs ∈ mapLC (φ := φ) ls, LayerOK wF wT gs := by
  intro gs hgs
  simp only [mapLC, List.mem_map] at hgs
  obtain ⟨gs', hgs', rfl⟩ := hgs
  exact layerOK_map hφ gs' (h gs' hgs')

lemma mapLC_length (ls : List (List (CG n))) : (mapLC (φ := φ) ls).length = ls.length := by simp [mapLC]

lemma mapLC_size (ls : List (List (CG n))) :
    ((mapLC (φ := φ) ls).map List.length).sum = (ls.map List.length).sum := by
  simp [mapLC, Function.comp_def]

end relabelC

end CG

end L3

namespace L3

section gS

variable {n : ℕ} {S : Set Gate}

/-- a single-qubit gate of the set on wire `w` -/
def mk1S (M : Matrix Bool Bool ℂ) (hM : Gate.ofMatrix1 M ∈ S) (w : Fin n) :
    GateApp S n :=
  ⟨Gate.ofMatrix1 M, hM, ⟨![w], by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

/-- a two-qubit gate of the set on wires `c, t` -/
def mk2S (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : Gate.ofMatrix2 M ∈ S)
    (c t : Fin n) (h : c ≠ t) : GateApp S n :=
  ⟨Gate.ofMatrix2 M, hM, ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; simp at hab; exact h hab
    · exfalso; simp at hab; exact h hab.symm
    · rfl⟩⟩

lemma mk1S_range (M : Matrix Bool Bool ℂ) (hM : Gate.ofMatrix1 M ∈ S) (w : Fin n) :
    Set.range (mk1S M hM w).wires = {w} := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    have h1 : ∀ b : Fin 1, (![w] : Fin 1 → Fin n) b = w := fun b => Matrix.cons_val_fin_one w ![] b
    exact Set.mem_singleton_iff.mpr (h1 a)
  · rintro rfl; exact ⟨(0 : Fin 1), rfl⟩

lemma mk2S_range (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : Gate.ofMatrix2 M ∈ S)
    (c t : Fin n) (h : c ≠ t) : Set.range (mk2S M hM c t h).wires = {c, t} := by
  ext u
  constructor
  · rintro ⟨a, rfl⟩
    show (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n))
    have : ∀ a : Fin 2, (![c, t] : Fin 2 → Fin n) a ∈ ({c, t} : Set (Fin n)) := by
      intro a; fin_cases a <;> simp
    exact this a
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), rfl⟩
    · exact ⟨(1 : Fin 2), rfl⟩

lemma mk1S_diag (d : Bool → ℂ) (hM : Gate.ofMatrix1 (Matrix.diagonal d) ∈ S) (w : Fin n) :
    embedOp (mk1S (Matrix.diagonal d) hM w).gate.mat (mk1S (Matrix.diagonal d) hM w).wires =
      Matrix.diagonal (fun z => d (z w)) := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk1S (Matrix.diagonal d) hM w).wires → y a = z a then
      Matrix.diagonal d (y w) (z w) else 0) = Matrix.diagonal (fun z => d (z w)) y z
  simp only [mk1S_range, Set.mem_singleton_iff, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a, ¬a = w → y a = z a
    · rw [if_pos h1]
      have : y w ≠ z w := by
        intro h2; apply hyz; funext a; by_cases ha : a = w
        · rw [ha]; exact h2
        · exact h1 a ha
      simp [this]
    · rw [if_neg h1]

lemma mk2S_diag (d : Bool × Bool → ℂ) (hM : Gate.ofMatrix2 (Matrix.diagonal d) ∈ S)
    (c t : Fin n) (h : c ≠ t) :
    embedOp (mk2S (Matrix.diagonal d) hM c t h).gate.mat (mk2S (Matrix.diagonal d) hM c t h).wires =
      Matrix.diagonal (fun z => d (z c, z t)) := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk2S (Matrix.diagonal d) hM c t h).wires → y a = z a then
      Matrix.diagonal d (y c, y t) (z c, z t) else 0) = Matrix.diagonal (fun z => d (z c, z t)) y z
  simp only [mk2S_range, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    by_cases h1 : ∀ a, ¬a = c ∧ ¬a = t → y a = z a
    · rw [if_pos h1]
      have : (y c, y t) ≠ (z c, z t) := by
        intro h2
        simp only [Prod.mk.injEq] at h2
        apply hyz; funext a
        by_cases hac : a = c
        · rw [hac]; exact h2.1
        · by_cases hat : a = t
          · rw [hat]; exact h2.2
          · exact h1 a ⟨hac, hat⟩
      simp [this]
    · rw [if_neg h1]

open Classical in
/-- a layer from gate applications (empty if they overlap) -/
noncomputable def mkLayerS (gs : List (GateApp S n)) : Layer S n :=
  if h : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) then ⟨gs, h⟩
  else ⟨[], List.Pairwise.nil⟩

lemma mkLayerS_gates (gs : List (GateApp S n))
    (h : gs.Pairwise (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires))) :
    (mkLayerS gs).gates = gs := by
  unfold mkLayerS; rw [dif_pos h]

lemma single_layer_unitaryS (L : Layer S n) :
    LayeredCircuit.unitary [L] = Circuit.unitary L.gates := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit
  simp


end gS

end L3

set_option maxRecDepth 4000

namespace L3

section layout

variable (m l β : ℕ)

/-- ancilla labels of Theorem 8: address bits, four indicators, four comparator registers -/
abbrev AncTW := Fin m ⊕ Fin 4 ⊕ (Fin 4 × (Unit ⊕ AncW l β))

noncomputable instance instDecAncTW : DecidableEq (AncTW m l β) := Classical.decEq _

abbrev aTW := Fintype.card (AncTW m l β)

noncomputable def eTW : AncTW m l β ≃ Fin (aTW m l β) := Fintype.equivFin (AncTW m l β)

def sysWW : Fin (1 + aTW m l β) := Fin.castAdd _ (0 : Fin 1)

noncomputable def ancTW (q : AncTW m l β) : Fin (1 + aTW m l β) := Fin.natAdd 1 (eTW m l β q)

noncomputable def asmTW (s : Bool) (v : AncTW m l β → Bool) : Qubits (1 + aTW m l β) :=
  Fin.append (fun _ : Fin 1 => s) (fun k => v ((eTW m l β).symm k))

variable {m l β}

lemma asmT_sysW (s : Bool) (v : AncTW m l β → Bool) : asmTW m l β s v (sysWW m l β) = s := by
  simp [asmTW, sysWW, Fin.append_left]

lemma asmT_ancW (s : Bool) (v : AncTW m l β → Bool) (q : AncTW m l β) : asmTW m l β s v (ancTW m l β q) = v q := by
  simp [asmTW, ancTW, Fin.append_right]

lemma ancT_injW {q q' : AncTW m l β} (h : ancTW m l β q = ancTW m l β q') : q = q' := by
  have := congrArg Fin.val h
  simp only [ancTW, Fin.val_natAdd] at this
  exact (eTW m l β).injective (Fin.ext (by omega))

@[simp] lemma ancT_eq_iffW (q q' : AncTW m l β) : ancTW m l β q = ancTW m l β q' ↔ q = q' :=
  ⟨ancT_injW, fun h => h ▸ rfl⟩

lemma sys_ne_ancW (q : AncTW m l β) : sysWW m l β ≠ ancTW m l β q := by
  intro h; have := congrArg Fin.val h; simp [sysWW, ancTW] at this; omega

@[simp] lemma sys_eq_ancW (q : AncTW m l β) : sysWW m l β = ancTW m l β q ↔ False := ⟨sys_ne_ancW q, False.elim⟩
@[simp] lemma anc_eq_sysW (q : AncTW m l β) : ancTW m l β q = sysWW m l β ↔ False :=
  ⟨fun h => sys_ne_ancW q h.symm, False.elim⟩

lemma wireT_casesW (w : Fin (1 + aTW m l β)) : w = sysWW m l β ∨ ∃ q, w = ancTW m l β q := by
  refine Fin.addCases (fun o => ?_) (fun k => ?_) w
  · left; have : o = 0 := Subsingleton.elim _ _; subst this; rfl
  · right; exact ⟨(eTW m l β).symm k, by simp [ancTW]⟩

lemma stateT_eqW (z : Qubits (1 + aTW m l β)) (s : Bool) (v : AncTW m l β → Bool)
    (hs : z (sysWW m l β) = s) (hv : ∀ q, z (ancTW m l β q) = v q) : z = asmTW m l β s v := by
  funext w
  rcases wireT_casesW w with rfl | ⟨q, rfl⟩
  · rw [asmT_sysW, hs]
  · rw [asmT_ancW, hv]

/-- named ancillas -/
noncomputable def addrWW (j : Fin m) : Fin (1 + aTW m l β) := ancTW m l β (Sum.inl j)
noncomputable def indWW (j : Fin 4) : Fin (1 + aTW m l β) := ancTW m l β (Sum.inr (Sum.inl j))
noncomputable def outKW (k : Fin 4) : Fin (1 + aTW m l β) := ancTW m l β (Sum.inr (Sum.inr (k, Sum.inl ())))
noncomputable def wsKW (k : Fin 4) (q : AncW l β) : Fin (1 + aTW m l β) :=
  ancTW m l β (Sum.inr (Sum.inr (k, Sum.inr q)))

/-- the wire map of comparator `k` -/
noncomputable def phiKW (k : Fin 4) (u : Fin (RW m l β)) : Fin (1 + aTW m l β) :=
  if h : u.val < m then addrWW ⟨u.val, h⟩
  else if h2 : u.val = m then outKW k
  else wsKW k ((eAg (AncW l β)).symm ⟨u.val - (m + 1), by
    have hu : u.val < m + 1 + Fintype.card (AncW l β) := u.isLt
    omega⟩)

lemma phiK_inW (k : Fin 4) (j : Fin m) : phiKW k (inWg m (AncW l β) j) = addrWW j := by
  unfold phiKW
  rw [dif_pos (show (inWg m (AncW l β) j).val < m by rw [inWg_val]; exact j.isLt)]
  rfl

lemma phiK_outW (k : Fin 4) : phiKW k (outWg m (AncW l β)) = outKW k := by
  unfold phiKW
  rw [dif_neg (show ¬ (outWg m (AncW l β)).val < m by rw [outWg_val]; omega),
    dif_pos (show (outWg m (AncW l β)).val = m from outWg_val)]

lemma phiK_ancW (k : Fin 4) (q : AncW l β) : phiKW k (ancWg m (AncW l β) q) = wsKW k q := by
  unfold phiKW
  rw [dif_neg (show ¬ (ancWg m (AncW l β) q).val < m by rw [ancWg_val]; omega),
    dif_neg (show ¬ (ancWg m (AncW l β) q).val = m by rw [ancWg_val]; omega)]
  congr 1
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp [ancWg_val]

lemma phiK_injW (k : Fin 4) : Function.Injective (phiKW (m := m) (l := l) (β := β) k) := by
  intro u v huv
  rcases wireg_cases u with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩ <;>
    rcases wireg_cases v with ⟨j', rfl⟩ | rfl | ⟨q', rfl⟩ <;>
    simp only [phiK_inW, phiK_outW, phiK_ancW, addrWW, outKW, wsKW, ancT_eq_iffW, Sum.inl.injEq,
      Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_and] at huv <;>
    first | rfl | (subst huv; rfl) | (obtain ⟨-, rfl⟩ := huv; rfl) | exact absurd huv (by simp)

lemma comp_phiKW (k : Fin 4) (s : Bool) (v : AncTW m l β → Bool) :
    asmTW m l β s v ∘ phiKW k = asmg m (AncW l β) (fun j => v (Sum.inl j)) (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
      (fun q => v (Sum.inr (Sum.inr (k, Sum.inr q)))) := by
  apply stateg_eq
  · intro j; simp [phiK_inW, addrWW, asmT_ancW]
  · simp [phiK_outW, outKW, asmT_ancW]
  · intro q; simp [phiK_ancW, wsKW, asmT_ancW]

lemma phiK_rangeW (k : Fin 4) (w : Fin (1 + aTW m l β)) :
    w ∈ Set.range (phiKW (m := m) (l := l) (β := β) k) ↔
      (∃ j, w = addrWW j) ∨ w = outKW k ∨ ∃ q, w = wsKW k q := by
  constructor
  · rintro ⟨u, rfl⟩
    rcases wireg_cases u with ⟨j, rfl⟩ | rfl | ⟨q, rfl⟩
    · left; exact ⟨j, phiK_inW k j⟩
    · right; left; exact phiK_outW k
    · right; right; exact ⟨q, phiK_ancW k q⟩
  · rintro (⟨j, rfl⟩ | rfl | ⟨q, rfl⟩)
    · exact ⟨_, phiK_inW k j⟩
    · exact ⟨_, phiK_outW k⟩
    · exact ⟨_, phiK_ancW k q⟩

end layout

end L3


namespace L3

section classical

variable (m l β : ℕ) (hml : m ≤ 2 ^ l) (hβ : 1 ≤ β)

/-- comparator `k` with threshold `M` on the Theorem 8 register -/
noncomputable def CMPW (k : Fin 4) (M : ℕ) : List (List (CG (1 + aTW m l β))) :=
  CG.mapLC (φ := phiKW (m := m) (l := l) (β := β) k) (TOTW hml M hβ)

lemma CMP_okW (k : Fin 4) (M : ℕ) : ∀ gs ∈ CMPW m l β hml hβ k M, CG.LayerOK (2 ^ β) (2 ^ β) gs :=
  CG.mapLC_ok (phiK_injW k) _ (TOTW_ok hml M hβ)

variable {m l β}

/-- one comparator on a register whose workspace is clean -/
lemma CMP_actW (k : Fin 4) (M : ℕ) (hM : M < 2 ^ (2 ^ l)) (s : Bool) (v : AncTW m l β → Bool)
    (hws : ∀ q, v (Sum.inr (Sum.inr (k, Sum.inr q))) = false) :
    CG.evalC (CMPW m l β hml hβ k M) (asmTW m l β s v) =
      asmTW m l β s (Function.update v (Sum.inr (Sum.inr (k, Sum.inl ())))
        (xor (v (Sum.inr (Sum.inr (k, Sum.inl ())))) (thresh m M (fun j => v (Sum.inl j))))) := by
  have hcomp : asmTW m l β s v ∘ phiKW k = asmg m (AncW l β) (fun j => v (Sum.inl j)) (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
      (fun _ => false) := by
    rw [comp_phiKW]; congr 1; funext q; exact hws q
  have hev : CG.evalC (CMPW m l β hml hβ k M) (asmTW m l β s v) ∘ phiKW k =
      asmg m (AncW l β) (fun j => v (Sum.inl j)) (xor (v (Sum.inr (Sum.inr (k, Sum.inl ()))))
        (thresh m M (fun j => v (Sum.inl j)))) (fun _ => false) := by
    unfold CMPW
    rw [CG.evalC_map_comp (phiK_injW k), hcomp, TOTW_act hml M hβ hM]
  apply stateT_eqW
  · rw [CMPW, CG.evalC_map_off]
    · exact asmT_sysW s v
    · rw [phiK_rangeW]
      rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrWW, outKW, wsKW] at *
  · intro q
    rcases q with j | e | ⟨kk, u⟩
    · have := congrFun hev (inWg m (AncW l β) j)
      simp only [Function.comp_apply, phiK_inW, asmg_in] at this
      rw [show ancTW m l β (Sum.inl j) = addrWW j from rfl, this, Function.update_apply, if_neg (by simp)]
    · rw [CMPW, CG.evalC_map_off, asmT_ancW, Function.update_apply, if_neg (by simp)]
      rw [phiK_rangeW]
      rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrWW, outKW, wsKW] at *
    · by_cases hk : kk = k
      · subst hk
        rcases u with ⟨⟩ | q
        · have := congrFun hev (outWg m (AncW l β))
          simp only [Function.comp_apply, phiK_outW, asmg_out] at this
          rw [show ancTW m l β (Sum.inr (Sum.inr (kk, Sum.inl ()))) = outKW kk from rfl, this,
            Function.update_self]
        · have := congrFun hev (ancWg m (AncW l β) q)
          simp only [Function.comp_apply, phiK_ancW, asmg_anc] at this
          rw [show ancTW m l β (Sum.inr (Sum.inr (kk, Sum.inr q))) = wsKW kk q from rfl, this,
            Function.update_apply, if_neg (by simp), hws q]
      · rw [CMPW, CG.evalC_map_off, asmT_ancW, Function.update_apply, if_neg (by simp [hk])]
        rw [phiK_rangeW]
        rintro (⟨j, hj⟩ | hj | ⟨q, hq⟩) <;> simp [addrWW, outKW, wsKW, hk] at *

end classical

end L3


namespace L3

section classical2

variable {m l β : ℕ}

/-- the two indicator layers -/
noncomputable def IND1W : List (CG (1 + aTW m l β)) :=
  [CG.cx (outKW 0) (indWW 0), CG.cx (outKW 1) (indWW 1), CG.cx (outKW 2) (indWW 2), CG.x (indWW 3)]

noncomputable def IND2W : List (CG (1 + aTW m l β)) :=
  [CG.cx (outKW 0) (indWW 1), CG.cx (outKW 1) (indWW 2), CG.cx (outKW 2) (indWW 3)]

lemma IND1_okW : CG.LayerOK (2 ^ β) (2 ^ β) (IND1W (m := m) (l := l) (β := β)) := by
  constructor
  · intro g hg
    simp only [IND1W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [CG.Valid, outKW, indWW]
  · simp only [IND1W, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    repeat' constructor
    all_goals first
      | (intro _ h; exact h.elim)
      | simp [Set.disjoint_left, CG.wires, CG.cs, CG.ts, outKW, indWW]

lemma IND2_okW : CG.LayerOK (2 ^ β) (2 ^ β) (IND2W (m := m) (l := l) (β := β)) := by
  constructor
  · intro g hg
    simp only [IND2W, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [CG.Valid, outKW, indWW]
  · simp only [IND2W, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    repeat' constructor
    all_goals first
      | (intro _ h; exact h.elim)
      | simp [Set.disjoint_left, CG.wires, CG.cs, CG.ts, outKW, indWW]

/-- the clean input with address `x` -/
def vCW (x : Fin m → Bool) : AncTW m l β → Bool := Sum.elim x (fun _ => false)

/-- ancillas after computing thresholds and indicators -/
def vLW (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncTW m l β → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl e) =>
      if e = 0 then t₀ else if e = 1 then xor t₁ t₀ else if e = 2 then xor t₂ t₁ else !t₂
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

/-- ancillas after the three comparators -/
def vTW (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncTW m l β → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl _) => false
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

variable (hml : m ≤ 2 ^ l) (hβ : 1 ≤ β)

/-- the classical part `L` -/
noncomputable def LLW (M₀ M₁ M₂ : ℕ) : List (List (CG (1 + aTW m l β))) :=
  CMPW m l β hml hβ 0 M₀ ++ CMPW m l β hml hβ 1 M₁ ++ CMPW m l β hml hβ 2 M₂ ++ [IND1W, IND2W]

lemma LL_okW (M₀ M₁ M₂ : ℕ) : ∀ gs ∈ LLW hml hβ M₀ M₁ M₂, CG.LayerOK (2 ^ β) (2 ^ β) gs := by
  intro gs hgs
  simp only [LLW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hgs
  rcases hgs with ((h | h) | h) | rfl | rfl
  · exact CMP_okW m l β hml hβ 0 M₀ gs h
  · exact CMP_okW m l β hml hβ 1 M₁ gs h
  · exact CMP_okW m l β hml hβ 2 M₂ gs h
  · exact IND1_okW
  · exact IND2_okW

lemma addr_updW (v : AncTW m l β → Bool) (k : Fin 4) (val : Bool) :
    (fun j => Function.update v (Sum.inr (Sum.inr (k, Sum.inl ()))) val (Sum.inl j)) = fun j => v (Sum.inl j) := by
  funext j; rw [Function.update_of_ne (by simp)]

lemma cmps_actW (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (x : Fin m → Bool) (s : Bool) :
    CG.evalC (CMPW m l β hml hβ 0 M₀ ++ CMPW m l β hml hβ 1 M₁ ++ CMPW m l β hml hβ 2 M₂) (asmTW m l β s (vCW x)) =
      asmTW m l β s (vTW (thresh m M₀ x) (thresh m M₁ x) (thresh m M₂ x) x) := by
  rw [CG.evalC_append, CG.evalC_append]
  rw [CMP_actW hml hβ 0 M₀ h₀ s (vCW x) (fun q => rfl)]
  rw [CMP_actW hml hβ 1 M₁ h₁ s _ (fun q => by rw [Function.update_of_ne (by simp)]; rfl)]
  rw [CMP_actW hml hβ 2 M₂ h₂ s _ (fun q => by
    rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl)]
  simp only [addr_updW]
  have hx : (fun j => vCW (l := l) (β := β) x (Sum.inl j)) = x := rfl
  rw [hx]
  congr 1
  funext q
  rcases q with j | e | ⟨k, u⟩
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
  · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl
  · rcases u with ⟨⟩ | q
    · by_cases h0 : k = 0
      · subst h0
        rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_self]
        show xor false (thresh m M₀ x) = _
        rw [Bool.false_xor]; rfl
      · by_cases h1 : k = 1
        · subst h1
          rw [Function.update_of_ne (by simp), Function.update_self, Function.update_of_ne (by simp)]
          show xor false (thresh m M₁ x) = _
          rw [Bool.false_xor]; rfl
        · by_cases h2 : k = 2
          · subst h2
            rw [Function.update_self, Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
            show xor false (thresh m M₂ x) = _
            rw [Bool.false_xor]; rfl
          · have hk3 : k = 3 := by
              apply Fin.ext; have := k.isLt
              have h0' : k.val ≠ 0 := fun h => h0 (Fin.ext h)
              have h1' : k.val ≠ 1 := fun h => h1 (Fin.ext h)
              have h2' : k.val ≠ 2 := fun h => h2 (Fin.ext h)
              show k.val = 3; omega
            subst hk3
            rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_of_ne (by simp)]
            rfl
    · rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), Function.update_of_ne (by simp)]; rfl

/-- ancillas after the first indicator layer -/
def vI1W (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) : AncTW m l β → Bool
  | Sum.inl j => x j
  | Sum.inr (Sum.inl e) => if e = 0 then t₀ else if e = 1 then t₁ else if e = 2 then t₂ else true
  | Sum.inr (Sum.inr (k, Sum.inl _)) => if k = 0 then t₀ else if k = 1 then t₁ else if k = 2 then t₂ else false
  | Sum.inr (Sum.inr (_, Sum.inr _)) => false

lemma ind1_actW (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    IND1W.foldl (fun z g => g.fn z) (asmTW m l β s (vTW t₀ t₁ t₂ x)) = asmTW m l β s (vI1W t₀ t₁ t₂ x) := by
  apply stateT_eqW
  · rw [CG.fold_layerC _ IND1_okW]
    simp [IND1W, CG.ts, CG.cs, outKW, indWW, asmT_sysW]
  · intro q
    rw [CG.fold_layerC _ IND1_okW]
    rcases q with j | e | ⟨k, u⟩
    · simp [IND1W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vTW, vI1W]
    · fin_cases e <;> simp [IND1W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vTW, vI1W]
    · rcases u with ⟨⟩ | q
      · fin_cases k <;> simp [IND1W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vTW, vI1W]
      · simp [IND1W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vTW, vI1W]

lemma ind2_actW (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    IND2W.foldl (fun z g => g.fn z) (asmTW m l β s (vI1W t₀ t₁ t₂ x)) = asmTW m l β s (vLW t₀ t₁ t₂ x) := by
  apply stateT_eqW
  · rw [CG.fold_layerC _ IND2_okW]
    simp [IND2W, CG.ts, CG.cs, outKW, indWW, asmT_sysW]
  · intro q
    rw [CG.fold_layerC _ IND2_okW]
    rcases q with j | e | ⟨k, u⟩
    · simp [IND2W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vI1W, vLW]
    · fin_cases e <;> simp [IND2W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vI1W, vLW] <;>
        cases t₀ <;> cases t₁ <;> cases t₂ <;> rfl
    · rcases u with ⟨⟩ | q
      · fin_cases k <;> simp [IND2W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vI1W, vLW]
      · simp [IND2W, CG.ts, CG.cs, outKW, indWW, asmT_ancW, vI1W, vLW]

lemma ind_actW (t₀ t₁ t₂ : Bool) (x : Fin m → Bool) (s : Bool) :
    CG.evalC [IND1W, IND2W] (asmTW m l β s (vTW t₀ t₁ t₂ x)) = asmTW m l β s (vLW t₀ t₁ t₂ x) := by
  show IND2W.foldl (fun z g => g.fn z) (IND1W.foldl (fun z g => g.fn z) (asmTW m l β s (vTW t₀ t₁ t₂ x))) = _
  rw [ind1_actW, ind2_actW]

lemma LL_actW (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (x : Fin m → Bool) (s : Bool) :
    CG.evalC (LLW hml hβ M₀ M₁ M₂) (asmTW m l β s (vCW x)) =
      asmTW m l β s (vLW (thresh m M₀ x) (thresh m M₁ x) (thresh m M₂ x) x) := by
  unfold LLW
  rw [CG.evalC_append, cmps_actW hml hβ M₀ M₁ M₂ h₀ h₁ h₂, ind_actW]

end classical2

end L3


namespace L3

section quantum

variable {m l β : ℕ}

lemma memZW : Gate.ofMatrix1 pauliZ ∈ (gqacfGateSet (2 ^ β) (2 ^ β)) := by simp [gqacfGateSet]
lemma memSW : Gate.ofMatrix1 phaseS ∈ (gqacfGateSet (2 ^ β) (2 ^ β)) := by simp [gqacfGateSet]
lemma memSdgW : Gate.ofMatrix1 phaseSdg ∈ (gqacfGateSet (2 ^ β) (2 ^ β)) := by simp [gqacfGateSet]
lemma memCZW : Gate.ofMatrix2 cz ∈ (gqacfGateSet (2 ^ β) (2 ^ β)) := by simp [gqacfGateSet]
lemma memHW : Gate.ofMatrix1 hadamard ∈ (gqacfGateSet (2 ^ β) (2 ^ β)) := by simp [gqacfGateSet]

/-- phase functions of the diagonal gates -/
def phZW (b : Bool) : ℂ := if b then -1 else 1
def phSW (b : Bool) : ℂ := if b then Complex.I else 1
def phSdgW (b : Bool) : ℂ := if b then -Complex.I else 1
def phCZW (p : Bool × Bool) : ℂ := if p.1 && p.2 then -1 else 1

lemma embZW {n : ℕ} (w : Fin n) : embedOp (mk1S pauliZ (memZW (β := β)) w).gate.mat (mk1S pauliZ (memZW (β := β)) w).wires =
    Matrix.diagonal (fun z => phZW (z w)) := mk1S_diag (fun b => if b then -1 else 1) (memZW (β := β)) w
lemma embSW {n : ℕ} (w : Fin n) : embedOp (mk1S phaseS (memSW (β := β)) w).gate.mat (mk1S phaseS (memSW (β := β)) w).wires =
    Matrix.diagonal (fun z => phSW (z w)) := mk1S_diag (fun b => if b then Complex.I else 1) (memSW (β := β)) w
lemma embSdgW {n : ℕ} (w : Fin n) : embedOp (mk1S phaseSdg (memSdgW (β := β)) w).gate.mat (mk1S phaseSdg (memSdgW (β := β)) w).wires =
    Matrix.diagonal (fun z => phSdgW (z w)) := mk1S_diag (fun b => if b then -Complex.I else 1) (memSdgW (β := β)) w
lemma embCZW {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    embedOp (mk2S cz (memCZW (β := β)) c t h).gate.mat (mk2S cz (memCZW (β := β)) c t h).wires =
    Matrix.diagonal (fun z => phCZW (z c, z t)) := mk2S_diag (fun p => if p.1 && p.2 then -1 else 1) (memCZW (β := β)) c t h

lemma indW_neW (a b : Fin 4) (h : a ≠ b) : indWW (m := m) (l := l) (β := β) a ≠ indWW b := by
  simp [indWW, h]

lemma indW_ne_sysW (a : Fin 4) : indWW (m := m) (l := l) (β := β) a ≠ sysWW m l β := by
  simp [indWW]

noncomputable def SEL1W : Layer (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  mkLayerS [mk1S pauliZ (memZW (β := β)) (indWW 1), mk1S phaseSdg (memSdgW (β := β)) (indWW 2), mk1S phaseS (memSW (β := β)) (indWW 3)]
noncomputable def SEL1dW : Layer (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  mkLayerS [mk1S pauliZ (memZW (β := β)) (indWW 1), mk1S phaseS (memSW (β := β)) (indWW 2), mk1S phaseSdg (memSdgW (β := β)) (indWW 3)]
noncomputable def SEL2W : Layer (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  mkLayerS [mk2S cz (memCZW (β := β)) (indWW 2) (sysWW m l β) (indW_ne_sysW 2)]
noncomputable def SEL3W : Layer (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  mkLayerS [mk2S cz (memCZW (β := β)) (indWW 3) (sysWW m l β) (indW_ne_sysW 3)]

lemma pw3W {n : ℕ} (M₁ M₂ M₃ : Matrix Bool Bool ℂ) (h₁ : Gate.ofMatrix1 M₁ ∈ (gqacfGateSet (2 ^ β) (2 ^ β)))
    (h₂ : Gate.ofMatrix1 M₂ ∈ (gqacfGateSet (2 ^ β) (2 ^ β))) (h₃ : Gate.ofMatrix1 M₃ ∈ (gqacfGateSet (2 ^ β) (2 ^ β))) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [mk1S M₁ h₁ a, mk1S M₂ h₂ b, mk1S M₃ h₃ c].Pairwise
      (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, mk1S_range, Set.disjoint_singleton]
  refine ⟨⟨hab, hac⟩, hbc, ?_⟩
  intro _ h; exact h.elim

/-- the phase of `SELECT` on a basis state -/
noncomputable def selPhW (z : Qubits (1 + aTW m l β)) : ℂ :=
  phZW (z (indWW 1)) * phSdgW (z (indWW 2)) * phSW (z (indWW 3)) *
    phCZW (z (indWW 2), z (sysWW m l β)) * phCZW (z (indWW 3), z (sysWW m l β))

noncomputable def selPhdW (z : Qubits (1 + aTW m l β)) : ℂ :=
  phZW (z (indWW 1)) * phSW (z (indWW 2)) * phSdgW (z (indWW 3)) *
    phCZW (z (indWW 2), z (sysWW m l β)) * phCZW (z (indWW 3), z (sysWW m l β))

lemma sel_unitaryW : LayeredCircuit.unitary [SEL1W (m := m) (l := l) (β := β), SEL2W, SEL3W] =
    Matrix.diagonal (selPhW (m := m) (l := l) (β := β)) := by
  have e : ([SEL1W (m := m) (l := l) (β := β), SEL2W, SEL3W] : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β)) =
      [SEL1W] ++ [SEL2W] ++ [SEL3W] := rfl
  rw [e, lc_unitary_append, lc_unitary_append, single_layer_unitaryS, single_layer_unitaryS,
    single_layer_unitaryS]
  unfold SEL1W SEL2W SEL3W
  rw [mkLayerS_gates _ (pw3W _ _ _ _ _ _ _ _ _ (indW_neW 1 2 (by decide)) (indW_neW 1 3 (by decide))
      (indW_neW 2 3 (by decide))),
    mkLayerS_gates _ (by simp), mkLayerS_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.cons_append,
    List.singleton_append]
  rw [embZW, embSdgW, embSW, embCZW, embCZW]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [selPhW]
  ring

lemma seld_unitaryW : LayeredCircuit.unitary [SEL3W (m := m) (l := l) (β := β), SEL2W, SEL1dW] =
    Matrix.diagonal (selPhdW (m := m) (l := l) (β := β)) := by
  have e : ([SEL3W (m := m) (l := l) (β := β), SEL2W, SEL1dW] : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β)) =
      [SEL3W] ++ [SEL2W] ++ [SEL1dW] := rfl
  rw [e, lc_unitary_append, lc_unitary_append, single_layer_unitaryS, single_layer_unitaryS,
    single_layer_unitaryS]
  unfold SEL1dW SEL2W SEL3W
  rw [mkLayerS_gates _ (pw3W _ _ _ _ _ _ _ _ _ (indW_neW 1 2 (by decide)) (indW_neW 1 3 (by decide))
      (indW_neW 2 3 (by decide))),
    mkLayerS_gates _ (by simp), mkLayerS_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.cons_append,
    List.singleton_append]
  rw [embZW, embSdgW, embSW, embCZW, embCZW]
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  simp only [selPhdW]
  ring

end quantum

end L3


namespace L3

section hadamard

variable {n β : ℕ}

/-- the product of Hadamards on the wires `ws` -/
noncomputable def hadProdW (ws : List (Fin n)) : Matrix (Qubits n) (Qubits n) ℂ :=
  Matrix.of fun y z => if ∀ w, w ∉ ws → y w = z w then (ws.map (fun w => hadamard (y w) (z w))).prod
    else 0

lemma embHW (w : Fin n) : embedOp (mk1S hadamard (memHW (β := β)) w).gate.mat (mk1S hadamard (memHW (β := β)) w).wires =
    Matrix.of fun y z => if ∀ a, a ≠ w → y a = z a then hadamard (y w) (z w) else 0 := by
  ext y z
  show (if ∀ a : Fin n, a ∉ Set.range (mk1S hadamard (memHW (β := β)) w).wires → y a = z a then
      hadamard (y w) (z w) else 0) = _
  simp only [mk1S_range, Set.mem_singleton_iff, Matrix.of_apply]

lemma hadProd_consW (w : Fin n) (ws : List (Fin n)) (hw : w ∉ ws) :
    hadProdW ws * embedOp (mk1S hadamard (memHW (β := β)) w).gate.mat (mk1S hadamard (memHW (β := β)) w).wires =
      hadProdW (w :: ws) := by
  rw [embHW]
  ext y z
  simp only [Matrix.mul_apply, hadProdW, Matrix.of_apply]
  -- only `u = update z w b` contribute
  have hsum : ∀ u : Qubits n, ((if ∀ a, a ∉ ws → y a = u a then (ws.map (fun a => hadamard (y a) (u a))).prod
      else 0) * (if ∀ a, a ≠ w → u a = z a then hadamard (u w) (z w) else 0)) =
      if u = Function.update z w (u w) then
        ((if ∀ a, a ∉ ws → y a = u a then (ws.map (fun a => hadamard (y a) (u a))).prod else 0) *
          hadamard (u w) (z w)) else 0 := by
    intro u
    by_cases hu : u = Function.update z w (u w)
    · have hc : ∀ a, a ≠ w → u a = z a := by
        intro a ha
        rw [hu, Function.update_of_ne ha]
      rw [if_pos hu, if_pos hc]
    · have hc : ¬ ∀ a, a ≠ w → u a = z a := by
        intro h
        apply hu
        funext a
        by_cases ha : a = w
        · subst ha; simp
        · rw [Function.update_of_ne ha]; exact h a ha
      rw [if_neg hu, if_neg hc, mul_zero]
  simp only [hsum]
  rw [← Finset.sum_filter]
  have hfil : Finset.univ.filter (fun u : Qubits n => u = Function.update z w (u w)) =
      Finset.univ.image (fun b : Bool => Function.update z w b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨u w, h.symm⟩
    · rintro ⟨b, rfl⟩; simp
  rw [hfil, Finset.sum_image (fun b _ b' _ h => by
    have := congrFun h w; simpa using this)]
  rw [Fintype.sum_bool]
  simp only [Function.update_self]
  -- the term with `b = y w` survives
  have hy : ∀ b : Bool, (∀ a, a ∉ ws → y a = Function.update z w b a) ↔
      (∀ a, a ∉ ws → a ≠ w → y a = z a) ∧ y w = b := by
    intro b
    constructor
    · intro h
      refine ⟨fun a ha haw => ?_, ?_⟩
      · have := h a ha; rwa [Function.update_of_ne haw] at this
      · have := h w hw; simpa using this
    · rintro ⟨h1, h2⟩ a ha
      by_cases haw : a = w
      · subst haw; simpa using h2
      · rw [Function.update_of_ne haw]; exact h1 a ha haw
  have hmap : ∀ b : Bool, (ws.map (fun a => hadamard (y a) (Function.update z w b a))) =
      ws.map (fun a => hadamard (y a) (z a)) := by
    intro b
    apply List.map_congr_left
    intro a ha
    have : a ≠ w := fun h => hw (h ▸ ha)
    rw [Function.update_of_ne this]
  simp only [hmap]
  have hcond : (∀ a, a ∉ w :: ws → y a = z a) ↔ (∀ a, a ∉ ws → a ≠ w → y a = z a) := by
    simp only [List.mem_cons, not_or]
    constructor
    · intro h a ha haw; exact h a ⟨haw, ha⟩
    · intro h a ha; exact h a ha.2 ha.1
  rw [List.map_cons, List.prod_cons]
  by_cases h1 : ∀ a, a ∉ ws → a ≠ w → y a = z a
  · rw [if_pos (hcond.mpr h1)]
    cases hyw : y w
    · have hT : ¬ (∀ a, a ∉ ws → y a = Function.update z w true a) := fun h => by
        have := ((hy true).mp h).2; rw [hyw] at this; exact Bool.false_ne_true this
      have hF : (∀ a, a ∉ ws → y a = Function.update z w false a) := (hy false).mpr ⟨h1, hyw⟩
      rw [if_neg hT, if_pos hF]
      ring
    · have hF : ¬ (∀ a, a ∉ ws → y a = Function.update z w false a) := fun h => by
        have := ((hy false).mp h).2; rw [hyw] at this; exact Bool.false_ne_true this.symm
      have hT : (∀ a, a ∉ ws → y a = Function.update z w true a) := (hy true).mpr ⟨h1, hyw⟩
      rw [if_pos hT, if_neg hF]
      ring
  · have hT : ¬ (∀ a, a ∉ ws → y a = Function.update z w true a) := fun h => h1 ((hy true).mp h).1
    have hF : ¬ (∀ a, a ∉ ws → y a = Function.update z w false a) := fun h => h1 ((hy false).mp h).1
    rw [if_neg (fun h => h1 (hcond.mp h)), if_neg hT, if_neg hF]
    ring

lemma hadProd_nilW : hadProdW ([] : List (Fin n)) = 1 := by
  ext y z
  simp only [hadProdW, Matrix.of_apply, List.not_mem_nil, not_false_eq_true, forall_const,
    List.map_nil, List.prod_nil, Matrix.one_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg (fun h' => h (funext h')), if_neg h]

lemma hadLayer_unitaryW (ws : List (Fin n)) (hnd : ws.Nodup) :
    Circuit.unitary (ws.map (fun w => mk1S hadamard (memHW (β := β)) w)) = hadProdW ws.reverse := by
  unfold Circuit.unitary
  induction ws with
  | nil => simp [hadProd_nilW]
  | cons w ws ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, List.map_map]
    rw [List.map_map] at ih
    rw [ih hnd.2]
    have := hadProd_consW (β := β) w ws.reverse (by simpa using hnd.1)
    rw [this]
    -- `hadProdW` does not depend on the order of the wires
    ext y z
    simp only [hadProdW, Matrix.of_apply, List.mem_cons, List.mem_reverse, List.mem_append,
      List.mem_singleton, List.map_cons, List.map_append, List.map_reverse, List.prod_cons,
      List.prod_append, List.prod_reverse, List.map_nil, List.prod_nil, List.prod_singleton]
    by_cases h : ∀ a, ¬(a = w ∨ a ∈ ws) → y a = z a
    · rw [if_pos (by intro a ha; exact h a (by tauto)), if_pos (by intro a ha; exact h a (by tauto))]
      ring
    · rw [if_neg (by intro h'; exact h (fun a ha => h' a (by tauto))),
        if_neg (by intro h'; exact h (fun a ha => h' a (by tauto)))]

end hadamard

end L3


namespace L3

section intertw

variable {m l β : ℕ}

/-- the clean basis state with address `x` and system bit `s` -/
noncomputable def embW (p : Qubits m × Bool) : Qubits (1 + aTW m l β) := asmTW m l β p.2 (vCW p.1)

lemma emb_injW : Function.Injective (embW (m := m) (l := l) (β := β)) := by
  rintro ⟨x, s⟩ ⟨x', s'⟩ h
  have hs : s = s' := by
    have := congrFun h (sysWW m l β); simpa [embW, asmT_sysW] using this
  have hx : x = x' := by
    funext j
    have := congrFun h (ancTW m l β (Sum.inl j)); simpa [embW, asmT_ancW, vCW] using this
  rw [hs, hx]

/-- the isometry onto clean states -/
noncomputable def EmatW : Matrix (Qubits (1 + aTW m l β)) (Qubits m × Bool) ℂ :=
  Matrix.of fun y p => if y = embW p then 1 else 0

/-- `U * E` and `E * B`, defined with variable factors so that the matrix product instance is fixed -/
noncomputable def UEW (U : Matrix (Qubits (1 + aTW m l β)) (Qubits (1 + aTW m l β)) ℂ) :
    Matrix (Qubits (1 + aTW m l β)) (Qubits m × Bool) ℂ := U * EmatW (m := m) (l := l) (β := β)

noncomputable def EBW (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) :
    Matrix (Qubits (1 + aTW m l β)) (Qubits m × Bool) ℂ := EmatW (m := m) (l := l) (β := β) * B

lemma mul_Emat_applyW (U : Matrix (Qubits (1 + aTW m l β)) (Qubits (1 + aTW m l β)) ℂ) y p :
    UEW U y p = U y (embW p) := by
  simp [UEW, Matrix.mul_apply, EmatW]

lemma UE_mulW (U₁ U₂ : Matrix (Qubits (1 + aTW m l β)) (Qubits (1 + aTW m l β)) ℂ)
    (B₁ B₂ : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (h₁ : UEW U₁ = EBW B₁) (h₂ : UEW U₂ = EBW B₂) :
    UEW (U₁ * U₂) = EBW (B₁ * B₂) := by
  unfold UEW EBW at *
  rw [Matrix.mul_assoc, h₂, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc]

lemma Emat_mul_applyW (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (y : Qubits (1 + aTW m l β)) p :
    EBW (l := l) (β := β) B y p = if h : ∃ p', y = embW p' then B (Classical.choose h) p else 0 := by
  simp only [EBW, Matrix.mul_apply, EmatW, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (Classical.choose h)]
    · rw [if_pos (Classical.choose_spec h)]
    · intro b _ hb
      rw [if_neg]
      intro hy
      exact hb (emb_injW (hy.symm.trans (Classical.choose_spec h)))
    · simp
  · apply Finset.sum_eq_zero
    intro p' _
    rw [if_neg (fun hy => h ⟨p', hy⟩)]

lemma Emat_mul_embW (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (p' p : Qubits m × Bool) :
    EBW (l := l) (β := β) B (embW p') p = B p' p := by
  rw [Emat_mul_applyW, dif_pos ⟨p', rfl⟩]
  congr
  exact (emb_injW (Classical.choose_spec (⟨p', rfl⟩ : ∃ p'', embW (l := l) (β := β) p' = embW p''))).symm

lemma Emat_mul_offW (B : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (y : Qubits (1 + aTW m l β)) p
    (hy : ∀ p', y ≠ embW p') : EBW (l := l) (β := β) B y p = 0 := by
  rw [Emat_mul_applyW, dif_neg (fun ⟨p', h⟩ => hy p' h)]

/-- a diagonal-on-clean-states operator -/
lemma intertw_diagW (U : Matrix (Qubits (1 + aTW m l β)) (Qubits (1 + aTW m l β)) ℂ) (d : Qubits m × Bool → ℂ)
    (hU : ∀ y p, U y (embW p) = if y = embW p then d p else 0) :
    UEW U = EBW (l := l) (β := β) (Matrix.diagonal d) := by
  refine Matrix.ext fun y p => ?_
  rw [mul_Emat_applyW, hU]
  by_cases h : ∃ p', y = embW p'
  · obtain ⟨p', rfl⟩ := h
    refine Eq.trans ?_ (Emat_mul_embW (l := l) (β := β) (Matrix.diagonal d) p' p).symm
    rw [Matrix.diagonal_apply]
    by_cases hp : p' = p
    · subst hp; simp
    · rw [if_neg (fun h => hp (emb_injW h)), if_neg hp]
  · rw [if_neg (fun h' => h ⟨p, h'⟩)]
    exact (Emat_mul_offW (l := l) (β := β) _ y p (fun p' h' => h ⟨p', h'⟩)).symm

/-- the Hadamard transform on the address register -/
noncomputable def HAAW : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ :=
  Matrix.of fun p' p => if p'.2 = p.2 then ∏ j, hadamard (p'.1 j) (p.1 j) else 0

noncomputable def addrListW : List (Fin (1 + aTW m l β)) := (List.finRange m).map addrWW

lemma addrList_nodupW : (addrListW (m := m) (l := l) (β := β)).Nodup := by
  unfold addrListW
  apply List.Nodup.map _ (List.nodup_finRange m)
  intro a b h
  simpa [addrWW] using h

lemma mem_addrListW (w : Fin (1 + aTW m l β)) : w ∈ (addrListW (m := m) (l := l) (β := β)).reverse ↔ ∃ j, w = addrWW j := by
  simp [addrListW, eq_comm]

lemma emb_eq_iff_offW (y : Qubits (1 + aTW m l β)) (p : Qubits m × Bool) :
    (∀ w, w ∉ (addrListW (m := m) (l := l) (β := β)).reverse → y w = embW p w) ↔
      y = embW (fun j => y (addrWW j), p.2) := by
  constructor
  · intro h
    apply stateT_eqW
    · rw [h _ (by rw [mem_addrListW]; rintro ⟨j, hj⟩; simp [addrWW] at hj)]
      simp [embW, asmT_sysW]
    · intro q
      rcases q with j | q
      · rfl
      · rw [h _ (by rw [mem_addrListW]; rintro ⟨j, hj⟩; simp [addrWW] at hj)]
        simp [embW, asmT_ancW, vCW]
  · intro h w hw
    rw [mem_addrListW] at hw
    rcases wireT_casesW w with rfl | ⟨q, rfl⟩
    · rw [h]; simp [embW, asmT_sysW]
    · rcases q with j | q
      · exact absurd ⟨j, rfl⟩ hw
      · rw [h]; simp [embW, asmT_ancW, vCW]

lemma HA_intertwW : UEW (hadProdW (addrListW (m := m) (l := l) (β := β)).reverse) = EBW (l := l) (β := β) HAAW := by
  refine Matrix.ext fun y p => ?_
  rw [mul_Emat_applyW]
  simp only [hadProdW, Matrix.of_apply]
  by_cases h : ∀ w, w ∉ (addrListW (m := m) (l := l) (β := β)).reverse → y w = embW p w
  · rw [if_pos h]
    have hy := (emb_eq_iff_offW y p).mp h
    rw [hy, Emat_mul_embW]
    simp only [HAAW, Matrix.of_apply, if_true]
    rw [List.map_reverse, List.prod_reverse, addrListW, List.map_map, ← Fin.prod_univ_def]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Function.comp_apply]
    congr 1
    all_goals simp [embW, addrWW, asmT_ancW, vCW]
  · rw [if_neg h]
    by_cases h2 : ∃ p', y = embW p'
    · obtain ⟨p', rfl⟩ := h2
      refine Eq.trans ?_ (Emat_mul_embW (l := l) (β := β) HAAW p' p).symm
      simp only [HAAW, Matrix.of_apply]
      rw [if_neg]
      intro hs
      apply h
      intro w hw
      rw [mem_addrListW] at hw
      rcases wireT_casesW w with rfl | ⟨q, rfl⟩
      · simp [embW, asmT_sysW, hs]
      · rcases q with j | q
        · exact absurd ⟨j, rfl⟩ hw
        · simp [embW, asmT_ancW, vCW]
    · exact (Emat_mul_offW (l := l) (β := β) HAAW y p (fun p' h' => h2 ⟨p', h'⟩)).symm

lemma had_hadW (a c : Bool) : ∑ b, hadamard a b * hadamard b c = if a = c then 1 else 0 := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  cases a <;> cases c <;> simp [hadamard, Fintype.sum_bool] <;> linear_combination 2 * h2

lemma HAA_mul_selfW : HAAW (m := m) * HAAW (m := m) = 1 := by
  ext p'' p
  simp only [Matrix.mul_apply, HAAW, Matrix.of_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single p''.2]
  · simp only [if_true]
    by_cases hs : p''.2 = p.2
    · simp only [hs, if_true]
      have : ∑ x : Qubits m, (∏ j, hadamard (p''.1 j) (x j)) * ∏ j, hadamard (x j) (p.1 j) =
          ∏ j, ∑ b, hadamard (p''.1 j) b * hadamard b (p.1 j) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.prod_mul_distrib]
      rw [this]
      simp only [had_hadW]
      by_cases hx : p''.1 = p.1
      · rw [if_pos (Prod.ext hx hs)]; simp [hx]
      · rw [if_neg (fun h => hx (congrArg Prod.fst h))]
        obtain ⟨j, hj⟩ : ∃ j, p''.1 j ≠ p.1 j := by
          by_contra hc; push_neg at hc; exact hx (funext hc)
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
    · simp only [hs, if_false, Finset.sum_const_zero]
      rw [if_neg (fun h => hs (congrArg Prod.snd h))]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma HAA_conjTW : (HAAW (m := m)).conjTranspose = HAAW (m := m) := by
  ext p' p
  simp only [Matrix.conjTranspose_apply, HAAW, Matrix.of_apply]
  by_cases hs : p.2 = p'.2
  · rw [if_pos hs, if_pos hs.symm, star_prod]
    apply Finset.prod_congr rfl
    intro j _
    cases hp : p.1 j <;> cases hq : p'.1 j <;> simp [hadamard, Complex.conj_ofReal]
  · rw [if_neg hs, if_neg (Ne.symm hs), star_zero]

end intertw

end L3


namespace L3

section mpart

variable {m l β : ℕ}

lemma pdp_applyW (G F : Qubits (1 + aTW m l β) → Qubits (1 + aTW m l β)) (d : Qubits (1 + aTW m l β) → ℂ)
    (y z : Qubits (1 + aTW m l β)) :
    (permMat G * (Matrix.diagonal d * permMat F)) y z = if y = G (F z) then d (F z) else 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (F z)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma rg_lc_unitaryW (ls : List (List (CG (1 + aTW m l β)))) (h : ∀ gs ∈ ls, CG.LayerOK (2 ^ β) (2 ^ β) gs) :
    ((CG.mkLC (2 ^ β) (2 ^ β) ls)).unitary = permMat (CG.evalC ls) := by
  exact CG.mkLC_unitary ls h

variable (hml : m ≤ 2 ^ l) (hβ : 1 ≤ β)

/-- `L† · SELECT · L` and its adjoint variant -/
noncomputable def cMW (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β)) :
    LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  (CG.mkLC (2 ^ β) (2 ^ β) (LLW hml hβ M₀ M₁ M₂)) ++ sel ++ (CG.mkLC (2 ^ β) (2 ^ β) (LLW hml hβ M₀ M₁ M₂).reverse)

lemma cM_unitaryW (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β))
    (d : Qubits (1 + aTW m l β) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    (cMW hml hβ M₀ M₁ M₂ sel).unitary =
      permMat (CG.evalC (LLW hml hβ M₀ M₁ M₂).reverse) * (Matrix.diagonal d * permMat (CG.evalC (LLW hml hβ M₀ M₁ M₂))) := by
  unfold cMW
  rw [lc_unitary_append, lc_unitary_append, hsel, rg_lc_unitaryW _ (LL_okW hml hβ M₀ M₁ M₂),
    rg_lc_unitaryW _ (fun gs hgs => LL_okW hml hβ M₀ M₁ M₂ gs (List.mem_reverse.mp hgs))]

lemma cM_intertwW (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β))
    (d : Qubits (1 + aTW m l β) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    UEW (cMW hml hβ M₀ M₁ M₂ sel).unitary = EBW (l := l) (β := β) (Matrix.diagonal fun p =>
      d (asmTW m l β p.2 (vLW (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))) := by
  apply intertw_diagW
  intro y p
  rw [cM_unitaryW hml hβ M₀ M₁ M₂ sel d hsel, pdp_applyW]
  have hF : CG.evalC (LLW hml hβ M₀ M₁ M₂) (embW (l := l) (β := β) p) =
      asmTW m l β p.2 (vLW (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1) :=
    LL_actW hml hβ M₀ M₁ M₂ h₀ h₁ h₂ p.1 p.2
  have hG : CG.evalC (LLW hml hβ M₀ M₁ M₂).reverse (CG.evalC (LLW hml hβ M₀ M₁ M₂) (embW (l := l) (β := β) p)) = embW p :=
    CG.evalC_reverse _ (LL_okW hml hβ M₀ M₁ M₂) _
  rw [hG, hF]

/-- the reflection circuit: comparator `3` with threshold `1`, a `Z`, and the comparator again -/
noncomputable def ZLW : Layer (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) := mkLayerS [mk1S pauliZ (memZW (β := β)) (outKW 3)]

noncomputable def cRW : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  (CG.mkLC (2 ^ β) (2 ^ β) (CMPW m l β hml hβ 3 1)) ++ [ZLW] ++ (CG.mkLC (2 ^ β) (2 ^ β) (CMPW m l β hml hβ 3 1))

lemma ZL_unitaryW : LayeredCircuit.unitary [ZLW (m := m) (l := l) (β := β)] =
    Matrix.diagonal (fun z => phZW (z (outKW 3))) := by
  rw [single_layer_unitaryS, ZLW, mkLayerS_gates _ (by simp)]
  simp only [Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.prod_cons, List.prod_nil, mul_one]
  exact embZW _

lemma thresh_oneW (x : Qubits m) : thresh m 1 x = decide (x = fun _ => false) := by
  unfold thresh
  congr 1
  apply propext
  rw [Nat.lt_one_iff]
  unfold intVal
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext j
    have := h j (Finset.mem_univ j)
    by_contra hj
    have hj' : x j = true := by simpa using hj
    rw [if_pos hj'] at this
    exact absurd this (by positivity)
  · intro h j _
    rw [h]; simp

lemma cR_intertwW (hl : 1 < 2 ^ (2 ^ l)) :
    UEW (cRW (m := m) (l := l) (β := β) hml hβ).unitary =
      EBW (l := l) (β := β) (Matrix.diagonal fun p => if p.1 = (fun _ => false) then -1 else 1) := by
  apply intertw_diagW
  intro y p
  unfold cRW
  rw [lc_unitary_append, lc_unitary_append, ZL_unitaryW, rg_lc_unitaryW _ (CMP_okW m l β hml hβ 3 1),
    ← Matrix.mul_assoc, Matrix.mul_assoc, pdp_applyW]
  have h1 := CMP_actW hml hβ 3 1 hl p.2 (vCW p.1) (fun q => rfl)
  have hv : vCW (l := l) (β := β) p.1 (Sum.inr (Sum.inr (3, Sum.inl ()))) = false := rfl
  rw [hv, Bool.false_xor] at h1
  have h2 : CG.evalC (CMPW m l β hml hβ 3 1) (asmTW m l β p.2 (Function.update (vCW (l := l) (β := β) p.1)
      (Sum.inr (Sum.inr (3, Sum.inl ()))) (thresh m 1 fun j => vCW (l := l) (β := β) p.1 (Sum.inl j)))) =
      asmTW m l β p.2 (vCW p.1) := by
    rw [CMP_actW hml hβ 3 1 hl p.2 _ (fun q => by rw [Function.update_of_ne (by simp)]; rfl)]
    congr 1
    funext q
    by_cases hq : q = Sum.inr (Sum.inr (3, Sum.inl ()))
    · subst hq
      rw [Function.update_self, Function.update_self, addr_updW, Bool.xor_self]; rfl
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
  have hx : (fun j => vCW (l := l) (β := β) p.1 (Sum.inl j)) = p.1 := rfl
  show (if y = CG.evalC (CMPW m l β hml hβ 3 1) (CG.evalC (CMPW m l β hml hβ 3 1) (embW p)) then
      phZW (CG.evalC (CMPW m l β hml hβ 3 1) (embW p) (outKW 3)) else 0) = _
  have he : embW (l := l) (β := β) p = asmTW m l β p.2 (vCW p.1) := rfl
  rw [he, h1, h2, outKW, asmT_ancW, Function.update_self, hx, thresh_oneW]
  by_cases h0 : p.1 = fun _ => false
  · simp [h0, phZW]
  · simp [h0, phZW]

end mpart

end L3


namespace L3

section assembly

variable {m l β : ℕ}

noncomputable def HALW : Layer (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  mkLayerS ((addrListW (m := m) (l := l) (β := β)).map (fun w => mk1S hadamard (memHW (β := β)) w))

lemma HAL_pwW : ((addrListW (m := m) (l := l) (β := β)).map (fun w => mk1S hadamard (memHW (β := β)) w)).Pairwise
    (fun g h => Disjoint (Set.range g.wires) (Set.range h.wires)) := by
  rw [List.pairwise_map]
  refine (addrList_nodupW (m := m) (l := l) (β := β)).imp ?_
  intro a b hab
  rw [mk1S_range, mk1S_range, Set.disjoint_singleton]
  exact hab

lemma cH_intertwW : UEW (LayeredCircuit.unitary [HALW (m := m) (l := l) (β := β)]) = EBW (l := l) (β := β) HAAW := by
  rw [single_layer_unitaryS, HALW, mkLayerS_gates _ HAL_pwW, hadLayer_unitaryW _ addrList_nodupW]
  exact HA_intertwW

variable (hml : m ≤ 2 ^ l) (hβ : 1 ≤ β)

/-- `W_z` with a given `SELECT` segment -/
noncomputable def cWW (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β)) :
    LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  [HALW] ++ cMW hml hβ M₀ M₁ M₂ sel ++ [HALW]

lemma cW_intertwW (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β))
    (d : Qubits (1 + aTW m l β) → ℂ) (hsel : sel.unitary = Matrix.diagonal d) :
    UEW (cWW hml hβ M₀ M₁ M₂ sel).unitary = EBW (l := l) (β := β) (HAAW * (Matrix.diagonal (fun p =>
      d (asmTW m l β p.2 (vLW (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))) * HAAW)) := by
  unfold cWW
  rw [lc_unitary_append, lc_unitary_append]
  exact UE_mulW _ _ _ _ cH_intertwW (UE_mulW _ _ _ _ (cM_intertwW hml hβ M₀ M₁ M₂ h₀ h₁ h₂ sel d hsel) cH_intertwW)

/-- the whole circuit `W_z R W_z† R W_z` -/
noncomputable def cCW (M₀ M₁ M₂ : ℕ) : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β) :=
  cWW hml hβ M₀ M₁ M₂ [SEL1W, SEL2W, SEL3W] ++ cRW hml hβ ++ cWW hml hβ M₀ M₁ M₂ [SEL3W, SEL2W, SEL1dW] ++ cRW hml hβ ++
    cWW hml hβ M₀ M₁ M₂ [SEL1W, SEL2W, SEL3W]

/-- the phase of `SELECT` on the computed state -/
noncomputable def phAW (M₀ M₁ M₂ : ℕ) (p : Qubits m × Bool) : ℂ :=
  selPhW (asmTW m l β p.2 (vLW (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))

noncomputable def phAdW (M₀ M₁ M₂ : ℕ) (p : Qubits m × Bool) : ℂ :=
  selPhdW (asmTW m l β p.2 (vLW (thresh m M₀ p.1) (thresh m M₁ p.1) (thresh m M₂ p.1) p.1))

noncomputable def RAW : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ :=
  Matrix.diagonal fun p => if p.1 = (fun _ => false) then -1 else 1

lemma cC_intertwW (M₀ M₁ M₂ : ℕ) (h₀ : M₀ < 2 ^ (2 ^ l)) (h₁ : M₁ < 2 ^ (2 ^ l)) (h₂ : M₂ < 2 ^ (2 ^ l))
    (hl : 1 < 2 ^ (2 ^ l)) :
    UEW (cCW hml hβ M₀ M₁ M₂).unitary = EBW (l := l) (β := β)
      ((HAAW * (Matrix.diagonal (phAW (l := l) (β := β) M₀ M₁ M₂) * HAAW)) * (RAW * ((HAAW * (Matrix.diagonal (phAdW (l := l) (β := β) M₀ M₁ M₂) * HAAW)) *
        (RAW * (HAAW * (Matrix.diagonal (phAW (l := l) (β := β) M₀ M₁ M₂) * HAAW)))))) := by
  unfold cCW
  rw [lc_unitary_append, lc_unitary_append, lc_unitary_append, lc_unitary_append]
  have hW := cW_intertwW hml hβ M₀ M₁ M₂ h₀ h₁ h₂ _ _ sel_unitaryW
  have hWd := cW_intertwW hml hβ M₀ M₁ M₂ h₀ h₁ h₂ _ _ seld_unitaryW
  have hR := cR_intertwW (m := m) (l := l) (β := β) hml hβ hl
  exact UE_mulW _ _ _ _ hW (UE_mulW _ _ _ _ hR (UE_mulW _ _ _ _ hWd (UE_mulW _ _ _ _ hR hW)))

end assembly

end L3


namespace L3

section alg

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sandwich_unitaryW (A : Matrix ι ι ℂ) (d : ι → ℂ) (hA : A * A = 1) (hAh : A.conjTranspose = A)
    (hd : ∀ i, star (d i) * d i = 1) : A * (Matrix.diagonal d * A) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs : star (A * (Matrix.diagonal d * A)) = A * (Matrix.diagonal (fun i => star (d i)) * A) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rfl
  rw [hs]
  calc A * (Matrix.diagonal d * A) * (A * (Matrix.diagonal (fun i => star (d i)) * A))
      = A * (Matrix.diagonal d * (A * A) * Matrix.diagonal (fun i => star (d i))) * A := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hA, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * star (d i)) = fun _ => (1 : ℂ) := by
        funext i; rw [mul_comm]; exact hd i
      rw [this, Matrix.diagonal_one, Matrix.mul_one, hA]

lemma sandwich_conjTW (A : Matrix ι ι ℂ) (d : ι → ℂ) (hAh : A.conjTranspose = A) :
    (A * (Matrix.diagonal d * A)).conjTranspose = A * (Matrix.diagonal (fun i => star (d i)) * A) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma amp_assocW (W R W' : Matrix ι ι ℂ) : W * (R * (W' * (R * W))) = W * R * W' * R * W := by
  simp only [Matrix.mul_assoc]

end alg

section phases

variable {m l β : ℕ}

lemma selPhd_eqW (z : Qubits (1 + aTW m l β)) : selPhdW z = star (selPhW z) := by
  unfold selPhdW selPhW
  simp only [star_mul']
  have h1 : ∀ b, star (phZW b) = phZW b := by intro b; cases b <;> simp [phZW]
  have h2 : ∀ b, star (phSW b) = phSdgW b := by intro b; cases b <;> simp [phSW, phSdgW]
  have h3 : ∀ b, star (phSdgW b) = phSW b := by intro b; cases b <;> simp [phSW, phSdgW]
  have h4 : ∀ p, star (phCZW p) = phCZW p := by intro p; simp only [phCZW]; split_ifs <;> simp
  rw [h1, h2, h3, h4, h4]

lemma selPh_normW (z : Qubits (1 + aTW m l β)) : star (selPhW z) * selPhW z = 1 := by
  unfold selPhW
  have h1 : ∀ b, star (phZW b) * phZW b = 1 := by intro b; cases b <;> simp [phZW]
  have h2 : ∀ b, star (phSW b) * phSW b = 1 := by intro b; cases b <;> simp [phSW]
  have h3 : ∀ b, star (phSdgW b) * phSdgW b = 1 := by intro b; cases b <;> simp [phSdgW]
  have h4 : ∀ p, star (phCZW p) * phCZW p = 1 := by intro p; simp only [phCZW]; split_ifs <;> simp
  simp only [star_mul']
  calc _ = (star (phZW (z (indWW 1))) * phZW (z (indWW 1))) * (star (phSdgW (z (indWW 2))) * phSdgW (z (indWW 2))) *
      (star (phSW (z (indWW 3))) * phSW (z (indWW 3))) *
      (star (phCZW (z (indWW 2), z (sysWW m l β))) * phCZW (z (indWW 2), z (sysWW m l β))) *
      (star (phCZW (z (indWW 3), z (sysWW m l β))) * phCZW (z (indWW 3), z (sysWW m l β))) := by ring
    _ = 1 := by rw [h1, h2, h3, h4, h4]; ring

lemma reflR_eqW : reflR (Sy := Bool) (fun _ : Fin m => false) = RAW (m := m) := by
  refine Matrix.ext fun p' p => ?_
  simp only [reflR, proj, V0, RAW, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply, smul_eq_mul]
  rcases p' with ⟨x', s'⟩
  rcases p with ⟨x, s⟩
  simp only [Prod.mk.injEq, Fintype.sum_bool]
  by_cases hx : x = fun _ => false
  · by_cases hx' : x' = fun _ => false
    · subst hx hx'
      cases s <;> cases s' <;> simp <;> norm_num
    · cases s <;> cases s' <;> simp [hx, hx'] <;> norm_num
  · cases s <;> cases s' <;> simp [hx] <;> (try norm_num) <;> (try (intro h; exact absurd h.symm hx)) <;>
      (split_ifs <;> simp_all)

lemma block_applyW' (W : Matrix (Qubits m × Bool) (Qubits m × Bool) ℂ) (s' s : Bool) :
    block (fun _ : Fin m => false) W s' s = W ((fun _ => false), s') ((fun _ => false), s) := by
  simp only [block, V0, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single ((fun _ => false), s)]
  · rw [Finset.sum_eq_single ((fun _ => false), s')]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Prod.ext h.1 h.2))]; simp
    · simp
  · intro b _ hb
    rw [if_neg (fun h => hb (Prod.ext h.1 h.2))]; simp
  · simp

lemma had_falseW (b : Bool) : hadamard false b = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [hadamard]
lemma had_falseW' (b : Bool) : hadamard b false = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [hadamard]

lemma WA_blockW (φ : Qubits m × Bool → ℂ) :
    block (fun _ : Fin m => false) (HAAW (m := m) * (Matrix.diagonal φ * HAAW (m := m))) =
      Matrix.diagonal (fun s => (1 / 2 ^ m : ℂ) * ∑ x, φ (x, s)) := by
  refine Matrix.ext fun s' s => ?_
  rw [block_applyW', Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, HAAW, Matrix.of_apply, Fintype.sum_prod_type, had_falseW, had_falseW',
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.diagonal_apply]
  have hr : (((Real.sqrt 2)⁻¹ : ℂ) ^ m) * (((Real.sqrt 2)⁻¹ : ℂ) ^ m) = 1 / 2 ^ m := by
    rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; rw [inv_pow, one_div]
  have key : ∀ x : Qubits m, ∑ σ : Bool, (if s' = σ then ((Real.sqrt 2)⁻¹ : ℂ) ^ m else 0) *
      (φ (x, σ) * (if σ = s then ((Real.sqrt 2)⁻¹ : ℂ) ^ m else 0)) =
      if s' = s then (1 / 2 ^ m : ℂ) * φ (x, s) else 0 := by
    intro x
    rw [Fintype.sum_bool]
    cases s' <;> cases s <;> simp <;> linear_combination (φ _) * hr
  simp only [key]
  split_ifs with hss
  · subst hss; rw [Finset.mul_sum]
  · simp

end phases

end L3


namespace L3

section count

variable {m l β : ℕ}

/-- the address value as an equivalence -/
noncomputable def eIntW (m : ℕ) : Qubits m ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans finFunctionFinEquiv

lemma eInt_valW (x : Qubits m) : ((eIntW m x : Fin (2 ^ m)) : ℕ) = intVal x := by
  unfold eIntW intVal
  rw [Equiv.trans_apply, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm, id]
  have hf : finTwoEquiv.symm false = 0 := by rw [Equiv.symm_apply_eq]; rfl
  have ht : finTwoEquiv.symm true = 1 := by rw [Equiv.symm_apply_eq]; rfl
  cases x i <;> simp [hf, ht]

lemma sum_intValW (g : ℕ → ℂ) : ∑ x : Qubits m, g (intVal x) = ∑ v ∈ Finset.range (2 ^ m), g v := by
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (eIntW m).sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [eInt_valW]

/-- the phase as a function of the address value -/
noncomputable def ph4W (M₀ M₁ M₂ : ℕ) (v : ℕ) (s : Bool) : ℂ :=
  if v < M₀ then 1 else if v < M₁ then -1 else
    if v < M₂ then -Complex.I * (if s then -1 else 1) else Complex.I * (if s then -1 else 1)

lemma phA_eqW (M₀ M₁ M₂ : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (p : Qubits m × Bool) :
    phAW (l := l) (β := β) M₀ M₁ M₂ p = ph4W M₀ M₁ M₂ (intVal p.1) p.2 := by
  unfold phAW selPhW ph4W
  simp only [indWW, asmT_ancW, asmT_sysW, vLW, thresh]
  simp only [Fin.isValue, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide, if_false, if_true]
  set v := intVal p.1
  by_cases h0 : v < M₀
  · have h1 : v < M₁ := by omega
    have h2 : v < M₂ := by omega
    simp [h0, h1, h2, phZW, phSW, phSdgW, phCZW]
  · by_cases h1 : v < M₁
    · have h2 : v < M₂ := by omega
      simp [h0, h1, h2, phZW, phSW, phSdgW, phCZW]
    · by_cases h2 : v < M₂
      · cases p.2 <;> simp [h0, h1, h2, phZW, phSW, phSdgW, phCZW]
      · cases p.2 <;> simp [h0, h1, h2, phZW, phSW, phSdgW, phCZW]

lemma sum_const_IcoW (a b : ℕ) (c : ℂ) (f : ℕ → ℂ) (hf : ∀ v, a ≤ v → v < b → f v = c) :
    ∑ v ∈ Finset.Ico a b, f v = (b - a : ℕ) * c := by
  rw [Finset.sum_congr rfl (fun v hv => hf v (Finset.mem_Ico.mp hv).1 (Finset.mem_Ico.mp hv).2)]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

lemma sum_ph4W (M₀ M₁ M₂ N : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (h2N : M₂ ≤ N) (s : Bool) :
    ∑ v ∈ Finset.range N, ph4W M₀ M₁ M₂ v s =
      (M₀ : ℂ) - ((M₁ - M₀ : ℕ) : ℂ) + ((M₂ - M₁ : ℕ) : ℂ) * (-Complex.I * (if s then -1 else 1)) +
        ((N - M₂ : ℕ) : ℂ) * (Complex.I * (if s then -1 else 1)) := by
  rw [← Finset.sum_range_add_sum_Ico _ (le_trans h01 (le_trans h12 h2N)),
    ← Finset.sum_Ico_consecutive _ h01 (le_trans h12 h2N), ← Finset.sum_Ico_consecutive _ h12 h2N]
  have e0 : ∑ v ∈ Finset.range M₀, ph4W M₀ M₁ M₂ v s = (M₀ : ℂ) := by
    rw [Finset.sum_congr rfl (fun v hv => show ph4W M₀ M₁ M₂ v s = 1 by
      unfold ph4W; rw [if_pos (Finset.mem_range.mp hv)])]
    simp
  rw [e0, sum_const_IcoW M₀ M₁ (-1) _ (fun v h1 h2 => by unfold ph4W; rw [if_neg (by omega), if_pos h2]),
    sum_const_IcoW M₁ M₂ _ _ (fun v h1 h2 => by unfold ph4W; rw [if_neg (by omega), if_neg (by omega), if_pos h2]),
    sum_const_IcoW M₂ N _ _ (fun v h1 h2 => by
      unfold ph4W; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)])]
  ring

end count

end L3


namespace L3

section vec

open scoped Matrix

variable {m l β : ℕ}

lemma Emat_mulVec_embW (u : Qubits m × Bool → ℂ) (p : Qubits m × Bool) :
    (EmatW (m := m) (l := l) (β := β) *ᵥ u) (embW p) = u p := by
  simp only [Matrix.mulVec, dotProduct, EmatW, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (emb_injW h).symm)]
  · simp

lemma Emat_mulVec_offW (u : Qubits m × Bool → ℂ) (y : Qubits (1 + aTW m l β)) (hy : ∀ p, y ≠ embW p) :
    (EmatW (m := m) (l := l) (β := β) *ᵥ u) y = 0 := by
  simp only [Matrix.mulVec, dotProduct, EmatW, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  apply Finset.sum_eq_zero
  intro p _
  rw [if_neg (hy p)]

lemma Emat_normW (u : Qubits m × Bool → ℂ) :
    ‖(WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ u) : EuclideanSpace ℂ (Qubits (1 + aTW m l β)))‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Qubits m × Bool))‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h1 : ∑ y : Qubits (1 + aTW m l β), ‖(EmatW (m := m) (l := l) (β := β) *ᵥ u) y‖ ^ 2 =
      ∑ y ∈ Finset.univ.image (embW (m := m) (l := l) (β := β)), ‖(EmatW (m := m) (l := l) (β := β) *ᵥ u) y‖ ^ 2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y _ hy
    have : ∀ p, y ≠ embW p := by
      intro p hp; apply hy; rw [hp]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    rw [Emat_mulVec_offW u y this]; simp
  simp only [WithLp.ofLp_toLp] at *
  rw [h1, Finset.sum_image (fun a _ b _ h => emb_injW h)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Emat_mulVec_embW]

/-- a one-qubit vector as a `Bool`-indexed vector -/
noncomputable def toBW (ψ : EuclideanSpace ℂ (Qubits 1)) : Bool → ℂ := fun b => ψ (fun _ => b)

lemma qubits1_eqW (z : Qubits 1) : z = fun _ => z 0 := by
  funext i; rw [Subsingleton.elim i 0]

lemma toB_normW (ψ : EuclideanSpace ℂ (Qubits 1)) :
    ‖(WithLp.toLp 2 (toBW ψ) : EuclideanSpace ℂ Bool)‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [WithLp.ofLp_toLp, toBW]
  let e : Bool ≃ Qubits 1 := ⟨fun b => fun _ => b, fun z => z 0, fun b => rfl,
    fun z => (qubits1_eqW z).symm⟩
  exact (e.sum_comp (fun z => ‖ψ z‖ ^ 2))

lemma zav_eqW (ψ : EuclideanSpace ℂ (Qubits 1)) :
    zeroAncillaVec ψ (aTW m l β) =
      WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toBW ψ)) := by
  unfold zeroAncillaVec
  congr 1
  funext z
  by_cases h : (qubitsAppendEquiv 1 (aTW m l β) z).2 = fun _ => false
  · rw [if_pos h]
    have hz : z = embW ((fun _ => false), z (sysWW m l β)) := by
      apply stateT_eqW
      · simp [embW, asmT_sysW]
      · intro q
        have := congrFun h (eTW m l β q)
        simp only [qubitsAppendEquiv, Equiv.coe_fn_mk] at this
        rcases q with j | q
        · simpa [embW, asmT_ancW, vCW, ancTW] using this
        · simpa [embW, asmT_ancW, vCW, ancTW] using this
    rw [hz, Emat_mulVec_embW]
    simp only [Matrix.mulVec, dotProduct, V0, Matrix.of_apply, true_and, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, toBW]
    rw [← hz]
    have h1 : (qubitsAppendEquiv 1 (aTW m l β) z).1 = fun _ => z (sysWW m l β) := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [qubitsAppendEquiv, sysWW]
    rw [h1]
  · rw [if_neg h]
    by_cases h2 : ∃ p, z = embW (l := l) (β := β) p
    · obtain ⟨p, rfl⟩ := h2
      rw [Emat_mulVec_embW]
      simp only [Matrix.mulVec, dotProduct, V0, Matrix.of_apply]
      symm
      apply Finset.sum_eq_zero
      intro s _
      rw [if_neg]; · simp
      rintro ⟨h1, -⟩
      apply h
      funext k
      simp only [qubitsAppendEquiv, Equiv.coe_fn_mk]
      have : (Fin.natAdd 1 k : Fin (1 + aTW m l β)) = ancTW m l β ((eTW m l β).symm k) := by simp [ancTW]
      rw [this]
      rcases hq : (eTW m l β).symm k with j | q
      · simp [embW, asmT_ancW, vCW, h1]
      · simp [embW, asmT_ancW, vCW]
    · rw [Emat_mulVec_offW _ _ (fun p hp => h2 ⟨p, hp⟩)]

lemma toB_actW (U : Matrix Bool Bool ℂ) (ψ : EuclideanSpace ℂ (Qubits 1)) :
    toBW (act (U.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) ψ) = U *ᵥ toBW ψ := by
  funext b
  simp only [toBW, act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  let e : Bool ≃ Qubits 1 := ⟨fun b => fun _ => b, fun z => z 0, fun b => rfl,
    fun z => (qubits1_eqW z).symm⟩
  exact (e.sum_comp (fun z => U b (z 0) * ψ z)).symm

end vec

end L3


namespace L3

section coreW

open scoped Matrix

variable {m l β : ℕ}

lemma sum_phAW (M₀ M₁ M₂ : ℕ) (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂) (h2N : M₂ ≤ 2 ^ m) (s : Bool) :
    ∑ x : Qubits m, phAW (l := l) (β := β) M₀ M₁ M₂ (x, s) =
      (M₀ : ℂ) - ((M₁ - M₀ : ℕ) : ℂ) + ((M₂ - M₁ : ℕ) : ℂ) * (-Complex.I * (if s then -1 else 1)) +
        ((2 ^ m - M₂ : ℕ) : ℂ) * (Complex.I * (if s then -1 else 1)) := by
  have : ∀ x : Qubits m, phAW (l := l) (β := β) M₀ M₁ M₂ (x, s) = ph4W M₀ M₁ M₂ (intVal x) s :=
    fun x => phA_eqW M₀ M₁ M₂ h01 h12 (x, s)
  simp only [this]
  rw [sum_intValW (fun v => ph4W M₀ M₁ M₂ v s), sum_ph4W M₀ M₁ M₂ _ h01 h12 h2N]

theorem coreW (θ δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 8) (hml1 : m + 1 ≤ 2 ^ l) (hβ : 1 ≤ β) (n : Fin 4 → ℕ)
    (hn : ∑ j, n j = 2 ^ m)
    (hz : ‖(((n 0 : ℂ) - n 1) + Complex.I * ((n 2 : ℂ) - n 3)) / 2 ^ m
          - Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) / 2‖ ≤ δ) :
    CleanlyApproxWith (cCW (m := m) (l := l) (β := β) (by omega) hβ (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary
      (rzQ θ) (-1) (5 * δ) := by
  have hml : m ≤ 2 ^ l := by omega
  have hsum : n 0 + n 1 + n 2 + n 3 = 2 ^ m := by
    rw [← hn, Fin.sum_univ_four]
  have h01 : n 0 ≤ n 0 + n 1 := by omega
  have h12 : n 0 + n 1 ≤ n 0 + n 1 + n 2 := by omega
  have h2N : n 0 + n 1 + n 2 ≤ 2 ^ m := by omega
  have hbig : 2 ^ m < 2 ^ (2 ^ l) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hM0 : n 0 < 2 ^ (2 ^ l) := by omega
  have hM1 : n 0 + n 1 < 2 ^ (2 ^ l) := by omega
  have hM2 : n 0 + n 1 + n 2 < 2 ^ (2 ^ l) := by omega
  have hl : 1 < 2 ^ (2 ^ l) := Nat.one_lt_two_pow (by positivity)
  have hI := cC_intertwW hml hβ (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) hM0 hM1 hM2 hl
  -- the amplified operator
  set φ := phAW (l := l) (β := β) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) with hφ
  have hφd : phAdW (l := l) (β := β) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2) = fun p => star (φ p) := by
    funext p; simp only [phAdW, hφ, phAW, selPhd_eqW]
  set W := HAAW (m := m) * (Matrix.diagonal φ * HAAW (m := m)) with hWdef
  have hWd : HAAW (m := m) * (Matrix.diagonal (phAdW (l := l) (β := β) (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)) * HAAW (m := m)) =
      W.conjTranspose := by
    rw [hφd, hWdef, sandwich_conjTW _ _ HAA_conjTW]
  have hamp : W * (RAW * (W.conjTranspose * (RAW * W))) = amp (fun _ : Fin m => false) W := by
    rw [amp_assocW, ← reflR_eqW]; rfl
  rw [hWd, hamp] at hI
  have hWu : W ∈ Matrix.unitaryGroup (Qubits m × Bool) ℂ :=
    sandwich_unitaryW _ _ HAA_mul_selfW HAA_conjTW (fun p => selPh_normW _)
  set z : ℂ := (((n 0 : ℂ) - n 1) + Complex.I * ((n 2 : ℂ) - n 3)) / 2 ^ m with hzdef
  have hB : block (fun _ : Fin m => false) W = Matrix.diagonal fun b => if b then z else (starRingEnd ℂ) z := by
    rw [hWdef, WA_blockW]
    congr 1
    funext s
    rw [sum_phAW _ _ _ h01 h12 h2N]
    have e1 : ((n 0 + n 1 - n 0 : ℕ) : ℂ) = n 1 := by rw [Nat.add_sub_cancel_left]
    have e2 : ((n 0 + n 1 + n 2 - (n 0 + n 1) : ℕ) : ℂ) = n 2 := by rw [Nat.add_sub_cancel_left]
    have e3 : ((2 ^ m - (n 0 + n 1 + n 2) : ℕ) : ℂ) = n 3 := by
      rw [show 2 ^ m - (n 0 + n 1 + n 2) = n 3 by omega]
    rw [e1, e2, e3]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
    cases s
    · simp only [Bool.false_eq_true, if_false, hzdef, map_div₀, map_add, map_sub, map_mul,
        Complex.conj_I, map_natCast, map_pow, map_ofNat]
      field_simp
      ring
    · simp only [if_true, hzdef]
      field_simp
      ring
  obtain ⟨-, hop, h5, -⟩ := lemma_5 (fun _ : Fin m => false) θ δ hδ0 hδ1 W hWu z hB hz
  -- the vector estimate
  intro ψ
  rw [zav_eqW, zav_eqW, rzQ, toB_actW]
  have hact : act (cCW (m := m) (l := l) (β := β) hml hβ (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary
      (WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toBW ψ))) =
      WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ (amp (fun _ : Fin m => false) W *ᵥ
        (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toBW ψ))) := by
    unfold act
    congr 1
    rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    have : (cCW (m := m) (l := l) (β := β) hml hβ (n 0) (n 0 + n 1) (n 0 + n 1 + n 2)).unitary * EmatW (m := m) (l := l) (β := β) =
        EmatW (m := m) (l := l) (β := β) * amp (fun _ : Fin m => false) W := hI
    rw [this]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hact]
  have hcomb : (WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ (amp (fun _ : Fin m => false) W *ᵥ
        (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ toBW ψ))) : EuclideanSpace ℂ (Qubits (1 + aTW m l β))) -
      (-1 : ℂ) • (WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ (V0 (Sy := Bool) (fun _ : Fin m => false) *ᵥ
        (ShendeQSD.Synthesis.rz θ *ᵥ toBW ψ)))) =
      WithLp.toLp 2 (EmatW (m := m) (l := l) (β := β) *ᵥ ((amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) *ᵥ toBW ψ)) := by
    rw [neg_one_smul, sub_neg_eq_add, ← WithLp.toLp_add]
    congr 1
    rw [Matrix.add_mulVec, Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomb, Emat_normW]
  have hle := Matrix.l2_opNorm_mulVec (amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) (WithLp.toLp 2 (toBW ψ))
  have hn' : ‖(WithLp.toLp 2 (toBW ψ) : EuclideanSpace ℂ Bool)‖ = ‖ψ‖ := toB_normW ψ
  calc ‖(WithLp.toLp 2 ((amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) *ᵥ toBW ψ) :
          EuclideanSpace ℂ (Qubits m × Bool))‖
      ≤ specNorm (amp (fun _ : Fin m => false) W * V0 (Sy := Bool) (fun _ : Fin m => false) +
        V0 (Sy := Bool) (fun _ : Fin m => false) * ShendeQSD.Synthesis.rz θ) * ‖ψ‖ := by
        rw [← hn']; exact hle
    _ ≤ (Real.sqrt 13 * δ) * ‖ψ‖ := by gcongr
    _ ≤ 5 * δ * ‖ψ‖ := by gcongr

end coreW

end L3



namespace L3

section wres

lemma sum_flatMap' {α : Type} (L : List α) (f : α → List ℕ) :
    (L.flatMap f).sum = (L.map (fun a => (f a).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

lemma length_flat_const {α : Type} {N K : ℕ} (f : Fin N → List α) (h : ∀ j, (f j).length = K) :
    ((List.finRange N).flatMap f).length = N * K := by
  rw [List.length_flatMap]
  simp [h]

variable {m l β : ℕ}

lemma stepL_lsum (a b : ℕ) (hab : a < b) (hb : b ≤ l) (hd : b ≤ a + β) :
    ((stepL (m := m) a b hab hb hd).map List.length).sum ≤ 7 * 2 ^ l := by
  have hNB : 2 ^ (l - b) * 2 ^ (b - a) ≤ 2 ^ l := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : 2 ^ (l - b) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [stepL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [LF, length_flat_const (K := 2 ^ (b - a)) _ (fun j => by simp), LT,
    length_flat_const (K := 2 ^ (b - a) + 1) _ (fun j => by simp),
    LX1, length_flat_const (K := 2 ^ (b - a)) _ (fun j => by simp), LO,
    LX2, length_flat_const (K := 2 ^ (b - a) + 1) _ (fun j => by simp)]
  simp only [List.length_map, List.length_finRange]
  have e1 : 2 ^ (l - b) * (2 ^ (b - a) + 1) = 2 ^ (l - b) * 2 ^ (b - a) + 2 ^ (l - b) := by ring
  rw [e1]
  omega

variable (hml : m ≤ 2 ^ l) (M : ℕ) (hβ : 1 ≤ β)

lemma STEPS_len : (STEPS (m := m) (l := l) hβ).length = 5 * nSteps l β := by
  unfold STEPS
  rw [length_flat_const (K := 5) _ (fun i => by simp [stepI, stepL])]
  ring

lemma STEPS_lsum : ((STEPS (m := m) (l := l) hβ).map List.length).sum ≤ nSteps l β * (7 * 2 ^ l) := by
  unfold STEPS
  rw [List.map_flatMap, sum_flatMap']
  calc ((List.finRange (nSteps l β)).map (fun i => ((stepI (m := m) hβ i).map List.length).sum)).sum
      ≤ ((List.finRange (nSteps l β)).map (fun _ => 7 * 2 ^ l)).sum := by
        apply List.sum_le_sum; intro i _; exact stepL_lsum _ _ _ _ _
    _ = nSteps l β * (7 * 2 ^ l) := by simp

lemma TOTW_len : (TOTW (β := β) hml M hβ).length = 10 * nSteps l β + 7 := by
  simp [TOTW, FWDW, STEPS_len]; ring

lemma TOTW_lsum : ((TOTW (β := β) hml M hβ).map List.length).sum ≤
    2 * (2 * m + 2 ^ l + nSteps l β * (7 * 2 ^ l)) + 1 := by
  simp only [TOTW, FWDW, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 := STEPS_lsum (m := m) (l := l) hβ
  have h2 : (LAw (β := β) hml).length = m := by simp [LAw]
  have h3 : (LBw (β := β) hml M).length ≤ m := by
    unfold LBw
    rw [List.length_flatMap]
    calc ((List.finRange m).map (fun j => (if M.testBit j.val then
          [CG.cx (inWg m (AncW l β) j) (lW (lfi m l hml j))] else []).length)).sum
        ≤ ((List.finRange m).map (fun _ => 1)).sum := by
          apply List.sum_le_sum; intro j _; split_ifs <;> simp
      _ = m := by simp
  have h4 : (LCw (m := m) (l := l) (β := β) M).length = 2 ^ l := by simp [LCw]
  have h5 : (OUTW (m := m) (l := l) (β := β)).length = 1 := rfl
  omega

end wres

end L3

namespace L3

section wres2

variable {m l β : ℕ} (hml : m ≤ 2 ^ l) (hβ : 1 ≤ β)

lemma depth_singleS {S : Set Gate} {n : ℕ} (L : Layer S n) : LayeredCircuit.depth [L] = 1 := rfl
lemma size_singleS {S : Set Gate} {n : ℕ} (L : Layer S n) : LayeredCircuit.size [L] = L.gates.length := by
  simp [LayeredCircuit.size]

lemma cgc_depth (ls : List (List (CG (1 + aTW m l β)))) : (CG.mkLC (2 ^ β) (2 ^ β) ls).depth = ls.length :=
  CG.mkLC_depth ls
lemma cgc_size (ls : List (List (CG (1 + aTW m l β)))) :
    (CG.mkLC (2 ^ β) (2 ^ β) ls).size ≤ (ls.map List.length).sum := CG.mkLC_size ls

lemma CMPW_len (k : Fin 4) (M : ℕ) : (CMPW m l β hml hβ k M).length = 10 * nSteps l β + 7 := by
  rw [CMPW, CG.mapLC_length, TOTW_len]

lemma CMPW_lsum (k : Fin 4) (M : ℕ) : ((CMPW m l β hml hβ k M).map List.length).sum ≤
    2 * (2 * m + 2 ^ l + nSteps l β * (7 * 2 ^ l)) + 1 := by
  rw [CMPW, CG.mapLC_size]; exact TOTW_lsum hml M hβ

lemma LLW_len (M₀ M₁ M₂ : ℕ) : (LLW hml hβ M₀ M₁ M₂).length = 3 * (10 * nSteps l β + 7) + 2 := by
  simp only [LLW, List.length_append, CMPW_len, List.length_cons, List.length_nil]
  omega

lemma LLW_lsum (M₀ M₁ M₂ : ℕ) : ((LLW hml hβ M₀ M₁ M₂).map List.length).sum ≤
    3 * (2 * (2 * m + 2 ^ l + nSteps l β * (7 * 2 ^ l)) + 1) + 7 := by
  simp only [LLW, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h0 := CMPW_lsum hml hβ 0 M₀
  have h1 := CMPW_lsum hml hβ 1 M₁
  have h2 := CMPW_lsum hml hβ 2 M₂
  have : (IND1W (m := m) (l := l) (β := β)).length = 4 := rfl
  have : (IND2W (m := m) (l := l) (β := β)).length = 3 := rfl
  omega

lemma HALW_len : (HALW (m := m) (l := l) (β := β)).gates.length = m := by
  rw [HALW, mkLayerS_gates _ HAL_pwW]; simp [addrListW]

lemma selW_size : LayeredCircuit.size [SEL1W (m := m) (l := l) (β := β), SEL2W, SEL3W] ≤ 5 := by
  simp only [LayeredCircuit.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : (SEL1W (m := m) (l := l) (β := β)).gates.length ≤ 3 := by unfold SEL1W mkLayerS; split_ifs <;> simp
  have h2 : (SEL2W (m := m) (l := l) (β := β)).gates.length ≤ 1 := by unfold SEL2W mkLayerS; split_ifs <;> simp
  have h3 : (SEL3W (m := m) (l := l) (β := β)).gates.length ≤ 1 := by unfold SEL3W mkLayerS; split_ifs <;> simp
  omega

lemma seldW_size : LayeredCircuit.size [SEL3W (m := m) (l := l) (β := β), SEL2W, SEL1dW] ≤ 5 := by
  simp only [LayeredCircuit.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : (SEL1dW (m := m) (l := l) (β := β)).gates.length ≤ 3 := by unfold SEL1dW mkLayerS; split_ifs <;> simp
  have h2 : (SEL2W (m := m) (l := l) (β := β)).gates.length ≤ 1 := by unfold SEL2W mkLayerS; split_ifs <;> simp
  have h3 : (SEL3W (m := m) (l := l) (β := β)).gates.length ≤ 1 := by unfold SEL3W mkLayerS; split_ifs <;> simp
  omega

lemma cWW_depth (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β))
    (hs : sel.depth = 3) : (cWW hml hβ M₀ M₁ M₂ sel).depth = 2 * (3 * (10 * nSteps l β + 7) + 2) + 5 := by
  simp only [cWW, cMW, lc_depth_append, depth_singleS, cgc_depth, List.length_reverse, LLW_len, hs]
  ring

lemma cWW_size (M₀ M₁ M₂ : ℕ) (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β))
    (hs : sel.size ≤ 5) : (cWW hml hβ M₀ M₁ M₂ sel).size ≤
      2 * m + 2 * (3 * (2 * (2 * m + 2 ^ l + nSteps l β * (7 * 2 ^ l)) + 1) + 7) + 5 := by
  simp only [cWW, cMW, lc_size_append, size_singleS, HALW_len]
  have h1 := cgc_size (LLW hml hβ M₀ M₁ M₂)
  have h2 := cgc_size (LLW hml hβ M₀ M₁ M₂).reverse
  rw [List.map_reverse, List.sum_reverse] at h2
  have h3 := LLW_lsum hml hβ M₀ M₁ M₂
  omega

lemma cRW_depth : (cRW (m := m) (l := l) (β := β) hml hβ).depth = 2 * (10 * nSteps l β + 7) + 1 := by
  simp only [cRW, lc_depth_append, depth_singleS, cgc_depth, CMPW_len]
  ring

lemma cRW_size : (cRW (m := m) (l := l) (β := β) hml hβ).size ≤
    2 * (2 * (2 * m + 2 ^ l + nSteps l β * (7 * 2 ^ l)) + 1) + 1 := by
  simp only [cRW, lc_size_append, size_singleS]
  have h1 := cgc_size (CMPW m l β hml hβ 3 1)
  have h2 := CMPW_lsum hml hβ 3 1
  have h3 : (ZLW (m := m) (l := l) (β := β)).gates.length ≤ 1 := by unfold ZLW mkLayerS; split_ifs <;> simp
  omega

lemma cCW_depth (M₀ M₁ M₂ : ℕ) : (cCW hml hβ M₀ M₁ M₂).depth = 220 * nSteps l β + 183 := by
  have hs1 : LayeredCircuit.depth [SEL1W (m := m) (l := l) (β := β), SEL2W, SEL3W] = 3 := rfl
  have hs2 : LayeredCircuit.depth [SEL3W (m := m) (l := l) (β := β), SEL2W, SEL1dW] = 3 := rfl
  simp only [cCW, lc_depth_append, cWW_depth hml hβ M₀ M₁ M₂ _ hs1, cWW_depth hml hβ M₀ M₁ M₂ _ hs2, cRW_depth]
  ring

lemma cCW_size (M₀ M₁ M₂ : ℕ) : (cCW hml hβ M₀ M₁ M₂).size ≤
    6 * m + 22 * (2 * (2 * m + 2 ^ l + nSteps l β * (7 * 2 ^ l)) + 1) + 59 := by
  simp only [cCW, lc_size_append]
  have h1 := cWW_size hml hβ M₀ M₁ M₂ _ selW_size
  have h2 := cWW_size hml hβ M₀ M₁ M₂ _ seldW_size
  have h3 := cRW_size (m := m) (l := l) (β := β) hml hβ
  omega

lemma aTW_le : aTW m l β ≤ m + 8 + 4 * (2 * 2 ^ l * (2 + 2 ^ β + 2 ^ β * 2 ^ β)) := by
  have hn := card_node (l := l)
  simp only [aTW, AncTW, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, AncW, Anc,
    Fintype.card_bool]
  nlinarith [Nat.mul_le_mul_right (2 ^ β) hn, Nat.mul_le_mul_right (2 ^ β * 2 ^ β) hn]

end wres2

end L3

namespace L3

section unit

open scoped Matrix

lemma unit_of_mul {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (h : M * star M = 1) :
    M ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff.mpr h

lemma perm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (F : ι → ι) (hF : ∀ z, F (F z) = z) :
    (Matrix.of fun y z => if y = F z then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup ι ℂ := by
  apply unit_of_mul
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply]
  have hs : ∀ u, star (if z = F u then (1 : ℂ) else 0) = if u = F z then 1 else 0 := by
    intro u
    by_cases h : u = F z
    · subst h; simp [hF]
    · rw [if_neg h, if_neg (fun h' => h (by rw [h', hF])), star_zero]
  simp only [hs, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (F z)]
  · simp only [if_true]
    by_cases h : y = z
    · subst h; simp [hF]
    · rw [if_neg (by rw [hF]; exact h), if_neg h]
  · intro u _ hu; rw [if_neg hu]; split_ifs <;> rfl
  · simp

lemma diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (h : ∀ i, d i * star (d i) = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  apply unit_of_mul
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have : (fun i => d i * (star d) i) = fun _ => (1 : ℂ) := by funext i; exact h i
  rw [this, Matrix.diagonal_one]

def e1 : Qubits 1 ≃ Bool := ⟨fun b => b 0, fun c _ => c, fun b => by funext i; rw [Subsingleton.elim i 0], fun c => rfl⟩

def e2 : Qubits 2 ≃ Bool × Bool :=
  ⟨fun b => (b 0, b 1), fun p => ![p.1, p.2], fun b => by funext i; fin_cases i <;> rfl, fun p => rfl⟩

lemma submatrix_unitary {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (M : Matrix ι ι ℂ) (hM : M ∈ Matrix.unitaryGroup ι ℂ) : M.submatrix e e ∈ Matrix.unitaryGroup κ ℂ := by
  apply unit_of_mul
  have h := Matrix.mem_unitaryGroup_iff.mp hM
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    ← Matrix.star_eq_conjTranspose, h, Matrix.submatrix_one_equiv]

lemma ofMatrix1_unitary (M : Matrix Bool Bool ℂ) (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    (Gate.ofMatrix1 M).IsUnitary := submatrix_unitary e1 M hM

lemma ofMatrix2_unitary (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hM : M ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).IsUnitary := submatrix_unitary e2 M hM

lemma had_unitary : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  apply unit_of_mul
  ext a c
  rw [Matrix.mul_apply]
  have hs : ∀ b, star (hadamard c b) = hadamard b c := by
    intro b; cases b <;> cases c <;> simp [hadamard, Complex.conj_ofReal]
  simp only [Matrix.star_apply, hs]
  rw [had_had]; simp [Matrix.one_apply]

lemma X_unitary : pauliX ∈ Matrix.unitaryGroup Bool ℂ := by
  have : pauliX = Matrix.of fun y z => if y = (!z) then (1 : ℂ) else 0 := by
    ext a b; cases a <;> cases b <;> simp [pauliX]
  rw [this]; exact perm_unitary (fun z => !z) (fun z => by simp)

lemma Z_unitary : pauliZ ∈ Matrix.unitaryGroup Bool ℂ :=
  diag_unitary _ (fun i => by cases i <;> simp)

lemma S_unitary : phaseS ∈ Matrix.unitaryGroup Bool ℂ :=
  diag_unitary _ (fun i => by cases i <;> simp [Complex.ext_iff])

lemma Sdg_unitary : phaseSdg ∈ Matrix.unitaryGroup Bool ℂ :=
  diag_unitary _ (fun i => by cases i <;> simp [Complex.ext_iff])

lemma CZ_unitary : cz ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
  diag_unitary _ (fun i => by split_ifs <;> simp)

lemma CX_unitary : cnot ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  have : cnot = Matrix.of fun y z => if y = (z.1, xor z.2 z.1) then (1 : ℂ) else 0 := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [cnot, Prod.ext_iff]
  rw [this]
  exact perm_unitary (fun z => (z.1, xor z.2 z.1)) (fun z => by simp)

lemma gT_unitary (k : ℕ) : (gToffoli k).IsUnitary := by
  show gToffoliMat k ∈ Matrix.unitaryGroup (Qubits (k + 1)) ℂ
  apply perm_unitary
  intro z
  funext j
  by_cases hj : j = Fin.last k
  · subst hj
    simp only [Function.update_self]
    have : ∀ i : Fin k, Function.update z (Fin.last k)
        (xor (z (Fin.last k)) (decide (∀ i : Fin k, z i.castSucc = true))) i.castSucc = z i.castSucc := by
      intro i; rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
    simp only [this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]

lemma fO_unitary (k : ℕ) : (fanOut k).IsUnitary := by
  show fanOutMat k ∈ Matrix.unitaryGroup (Qubits (k + 1)) ℂ
  apply perm_unitary
  intro z
  funext j
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

lemma gqnc_unitary : ∀ g ∈ gqncGateSet, g.IsUnitary := by
  intro g hg
  simp only [gqncGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ofMatrix1_unitary _ had_unitary
  · exact ofMatrix1_unitary _ X_unitary
  · exact ofMatrix1_unitary _ Z_unitary
  · exact ofMatrix1_unitary _ S_unitary
  · exact ofMatrix1_unitary _ Sdg_unitary
  · exact ofMatrix2_unitary _ CX_unitary
  · exact ofMatrix2_unitary _ CZ_unitary
  · exact gT_unitary 2

lemma gqacf_unitary (wF wT : ℕ) : ∀ g ∈ gqacfGateSet wF wT, g.IsUnitary := by
  intro g hg
  simp only [gqacfGateSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq] at hg
  rcases hg with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, -, -, rfl⟩) | ⟨k, -, -, rfl⟩
  · exact ofMatrix1_unitary _ had_unitary
  · exact ofMatrix1_unitary _ X_unitary
  · exact ofMatrix1_unitary _ Z_unitary
  · exact ofMatrix1_unitary _ S_unitary
  · exact ofMatrix1_unitary _ Sdg_unitary
  · exact ofMatrix2_unitary _ CX_unitary
  · exact ofMatrix2_unitary _ CZ_unitary
  · exact fO_unitary k
  · exact gT_unitary k

end unit

end L3

namespace L3

section refined

variable {m l β : ℕ}

lemma stepL_lsum' (a b : ℕ) (hab : a < b) (hb : b ≤ l) (hd : b ≤ a + β) :
    ((stepL (m := m) a b hab hb hd).map List.length).sum ≤ 7 * 2 ^ (l - a) := by
  have hNB : 2 ^ (l - b) * 2 ^ (b - a) = 2 ^ (l - a) := by
    rw [← pow_add]; congr 1; omega
  have hN : 2 ^ (l - b) ≤ 2 ^ (l - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [stepL, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [LF, length_flat_const (K := 2 ^ (b - a)) _ (fun j => by simp), LT,
    length_flat_const (K := 2 ^ (b - a) + 1) _ (fun j => by simp),
    LX1, length_flat_const (K := 2 ^ (b - a)) _ (fun j => by simp), LO,
    LX2, length_flat_const (K := 2 ^ (b - a) + 1) _ (fun j => by simp)]
  simp only [List.length_map, List.length_finRange]
  have e1 : 2 ^ (l - b) * (2 ^ (b - a) + 1) = 2 ^ (l - b) * 2 ^ (b - a) + 2 ^ (l - b) := by ring
  rw [e1, hNB]
  omega

lemma geom_sum_pow (l D : ℕ) (hD : D ≤ l + 1) :
    ∑ i ∈ Finset.range D, 2 ^ (l - i) + 2 ^ (l + 1 - D) = 2 ^ (l + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, add_assoc, show 2 ^ (l - D) + 2 ^ (l + 1 - (D + 1)) = 2 ^ (l + 1 - D) by
      rw [show l + 1 - (D + 1) = l - D by omega, show l + 1 - D = (l - D) + 1 by omega, pow_succ]; ring]
    exact ih (by omega)

lemma nSteps_le (hβ : 1 ≤ β) : nSteps l β ≤ l := by
  unfold nSteps
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have : l ≤ β * l := Nat.le_mul_of_pos_left l hβ
  omega

lemma STEPS_lsum' (hβ : 1 ≤ β) : ((STEPS (m := m) (l := l) hβ).map List.length).sum ≤ 14 * 2 ^ l := by
  unfold STEPS
  rw [List.map_flatMap, sum_flatMap']
  have hb : ∀ i : Fin (nSteps l β), ((stepI (m := m) hβ i).map List.length).sum ≤ 7 * 2 ^ (l - i.val) := by
    intro i
    refine le_trans (stepL_lsum' _ _ _ _ _) ?_
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right (by norm_num)
    have : i.val ≤ i.val * β := Nat.le_mul_of_pos_right _ hβ
    omega
  calc ((List.finRange (nSteps l β)).map (fun i => ((stepI (m := m) hβ i).map List.length).sum)).sum
      ≤ ((List.finRange (nSteps l β)).map (fun i => 7 * 2 ^ (l - i.val))).sum := List.sum_le_sum (fun i _ => hb i)
    _ = 7 * ∑ i ∈ Finset.range (nSteps l β), 2 ^ (l - i) := by
        rw [← Fin.sum_univ_def, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => 2 ^ (l - i))]
    _ ≤ 14 * 2 ^ l := by
        have := geom_sum_pow l (nSteps l β) (by have := nSteps_le (l := l) hβ; omega)
        rw [pow_succ] at this
        have hS : ∑ i ∈ Finset.range (nSteps l β), 2 ^ (l - i) ≤ 2 ^ l * 2 := by
          rw [← this]; exact Nat.le_add_right _ _
        omega

variable (hml : m ≤ 2 ^ l) (M : ℕ) (hβ : 1 ≤ β)

lemma TOTW_lsum' : ((TOTW (β := β) hml M hβ).map List.length).sum ≤ 2 * (2 * m + 15 * 2 ^ l) + 1 := by
  simp only [TOTW, FWDW, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 := STEPS_lsum' (m := m) (l := l) hβ
  have h2 : (LAw (β := β) hml).length = m := by simp [LAw]
  have h3 : (LBw (β := β) hml M).length ≤ m := by
    unfold LBw
    rw [List.length_flatMap]
    calc ((List.finRange m).map (fun j => (if M.testBit j.val then
          [CG.cx (inWg m (AncW l β) j) (lW (lfi m l hml j))] else []).length)).sum
        ≤ ((List.finRange m).map (fun _ => 1)).sum := by
          apply List.sum_le_sum; intro j _; split_ifs <;> simp
      _ = m := by simp
  have h4 : (LCw (m := m) (l := l) (β := β) M).length = 2 ^ l := by simp [LCw]
  have h5 : (OUTW (m := m) (l := l) (β := β)).length = 1 := rfl
  omega

lemma CMPW_lsum' (k : Fin 4) (M : ℕ) : ((CMPW m l β hml hβ k M).map List.length).sum ≤
    2 * (2 * m + 15 * 2 ^ l) + 1 := by
  rw [CMPW, CG.mapLC_size]; exact TOTW_lsum' hml M hβ

lemma cCW_size' (M₀ M₁ M₂ : ℕ) : (cCW hml hβ M₀ M₁ M₂).size ≤
    6 * m + 22 * (2 * (2 * m + 15 * 2 ^ l) + 1) + 59 := by
  simp only [cCW, lc_size_append]
  have hS : ∀ (Ma Mb Mc : ℕ), ((LLW hml hβ Ma Mb Mc).map List.length).sum ≤ 3 * (2 * (2 * m + 15 * 2 ^ l) + 1) + 7 := by
    intro Ma Mb Mc
    simp only [LLW, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h0 := CMPW_lsum' hml hβ 0 Ma
    have h1 := CMPW_lsum' hml hβ 1 Mb
    have h2 := CMPW_lsum' hml hβ 2 Mc
    have : (IND1W (m := m) (l := l) (β := β)).length = 4 := rfl
    have : (IND2W (m := m) (l := l) (β := β)).length = 3 := rfl
    omega
  have hW : ∀ (sel : LayeredCircuit (gqacfGateSet (2 ^ β) (2 ^ β)) (1 + aTW m l β)), sel.size ≤ 5 →
      (cWW hml hβ M₀ M₁ M₂ sel).size ≤ 2 * m + 2 * (3 * (2 * (2 * m + 15 * 2 ^ l) + 1) + 7) + 5 := by
    intro sel hs
    simp only [cWW, cMW, lc_size_append, size_singleS, HALW_len]
    have h1 := cgc_size (LLW hml hβ M₀ M₁ M₂)
    have h2 := cgc_size (LLW hml hβ M₀ M₁ M₂).reverse
    rw [List.map_reverse, List.sum_reverse] at h2
    have h3 := hS M₀ M₁ M₂
    omega
  have hR : (cRW (m := m) (l := l) (β := β) hml hβ).size ≤ 2 * (2 * (2 * m + 15 * 2 ^ l) + 1) + 1 := by
    simp only [cRW, lc_size_append, size_singleS]
    have h1 := cgc_size (CMPW m l β hml hβ 3 1)
    have h2 := CMPW_lsum' hml hβ 3 1
    have h3 : (ZLW (m := m) (l := l) (β := β)).gates.length ≤ 1 := by unfold ZLW mkLayerS; split_ifs <;> simp
    omega
  have h1 := hW _ selW_size
  have h2 := hW _ seldW_size
  omega

end refined

end L3

namespace L3

section unif

/-- moving a layered circuit to a larger gate set -/
def liftApp {S S' : Set Gate} {n : ℕ} (h : S ⊆ S') (g : GateApp S n) : GateApp S' n := ⟨g.gate, h g.mem, g.wires⟩

def liftLayer {S S' : Set Gate} {n : ℕ} (h : S ⊆ S') (L : Layer S n) : Layer S' n :=
  ⟨L.gates.map (liftApp h), by rw [List.pairwise_map]; exact L.disjoint⟩

def liftLC {S S' : Set Gate} {n : ℕ} (h : S ⊆ S') (c : LayeredCircuit S n) : LayeredCircuit S' n :=
  c.map (liftLayer h)

lemma liftLC_unitary {S S' : Set Gate} {n : ℕ} (h : S ⊆ S') (c : LayeredCircuit S n) :
    (liftLC h c).unitary = c.unitary := by
  unfold LayeredCircuit.unitary LayeredCircuit.toCircuit Circuit.unitary liftLC
  congr 2
  simp only [List.map_map, Function.comp_def, liftLayer, liftApp, List.map_flatten]

lemma liftLC_depth {S S' : Set Gate} {n : ℕ} (h : S ⊆ S') (c : LayeredCircuit S n) :
    (liftLC h c).depth = c.depth := by simp [liftLC, LayeredCircuit.depth]

lemma liftLC_size {S S' : Set Gate} {n : ℕ} (h : S ⊆ S') (c : LayeredCircuit S n) :
    (liftLC h c).size = c.size := by
  simp [liftLC, LayeredCircuit.size, liftLayer, Function.comp_def]

lemma gqnc_sub (wF wT : ℕ) (hT : 2 ≤ wT) : gqncGateSet ⊆ gqacfGateSet wF wT := by
  intro g hg
  simp only [gqncGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gqacfGateSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (left; left; simp)
    | (right; exact ⟨2, by norm_num, hT, rfl⟩)

lemma logb_two_powG (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma clog_le_logbG (N : ℕ) (hN : 1 ≤ N) : (Nat.clog 2 N : ℝ) ≤ Real.logb 2 N + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.clog 2 N) with h0 | hpos
  · rw [h0]
    have : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN)
    push_cast; linarith
  · have hN2 : 1 < N := by
      by_contra h
      have : N = 1 := by omega
      subst this; simp at hpos
    have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hN2
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : ((Nat.clog 2 N - 1 : ℕ) : ℝ) ≤ Real.logb 2 N := by
      rw [← logb_two_powG]
      apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
      exact_mod_cast h1.le
    have : ((Nat.clog 2 N - 1 : ℕ) : ℝ) = (Nat.clog 2 N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    linarith

noncomputable def m8 (η : ℝ) : ℕ := (⌈Real.logb 2 (2 * Real.sqrt 2 / (η / 8))⌉).toNat
noncomputable def l8 (η : ℝ) : ℕ := Nat.clog 2 (m8 η + 1)

lemma m8_spec (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    ⌈Real.logb 2 (2 * Real.sqrt 2 / (η / 8))⌉ ≤ (m8 η : ℤ) ∧ 1 ≤ m8 η ∧ (m8 η : ℝ) ≤ 6 * precLog η := by
  set δ : ℝ := η / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  set K : ℤ := ⌈Real.logb 2 (2 * Real.sqrt 2 / δ)⌉ with hK
  have hm : K ≤ (m8 η : ℤ) := Int.self_le_toNat K
  have hlogK : Real.logb 2 (2 * Real.sqrt 2 / δ) ≤ 4 + precLog η := by
    have hs : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h1 : 2 * Real.sqrt 2 / δ ≤ (2 : ℝ) ^ 4 * (2 / η) := by
      rw [hδ, div_div_eq_mul_div, div_le_iff₀ h0]
      field_simp
      nlinarith
    calc Real.logb 2 (2 * Real.sqrt 2 / δ) ≤ Real.logb 2 ((2 : ℝ) ^ 4 * (2 / η)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = 4 + precLog η := by
          rw [Real.logb_mul (by positivity) (by positivity), logb_two_powG, precLog]; norm_num
  have hP1 : 1 ≤ precLog η := by
    rw [precLog, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    rw [le_div_iff₀ h0]; linarith
  have hlogpos : 0 < Real.logb 2 (2 * Real.sqrt 2 / δ) := by
    apply Real.logb_pos (by norm_num)
    rw [lt_div_iff₀ hδ0]
    have : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hK1 : 1 ≤ K := by rw [hK]; exact Int.one_le_ceil_iff.mpr hlogpos
  have hmK : (m8 η : ℝ) = (K : ℝ) := by
    unfold m8
    rw [← hδ, ← hK]
    have := Int.toNat_of_nonneg (show 0 ≤ K by omega)
    exact_mod_cast congrArg (fun t : ℤ => (t : ℝ)) this
  refine ⟨hm, ?_, ?_⟩
  · have : (1 : ℤ) ≤ (m8 η : ℤ) := le_trans hK1 hm
    exact_mod_cast this
  · have := Int.ceil_lt_add_one (Real.logb 2 (2 * Real.sqrt 2 / δ))
    rw [← hK] at this
    rw [hmK]; linarith

lemma P_third (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) : precLog (ε / 3) ≤ 3 * precLog ε := by
  have hP1 : 1 ≤ precLog ε := by
    rw [precLog, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    rw [le_div_iff₀ h0]; linarith
  have : precLog (ε / 3) = Real.logb 2 3 + precLog ε := by
    unfold precLog
    rw [← Real.logb_mul (by norm_num) (by positivity)]
    congr 1; field_simp
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, logb_two_powG]; norm_num
  have h3 : Real.logb 2 3 ≤ 2 := by
    calc Real.logb 2 3 ≤ Real.logb 2 4 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := h4
  linarith

/-- uniform bounded-width synthesis -/
lemma syn8 (θ η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    ∃ c : LayeredCircuit gqncGateSet (1 + aT (m8 η) (l8 η)), c.depth ≤ 88 * l8 η + 183 ∧
      c.size ≤ 94 * m8 η + 176 * 2 ^ l8 η + 81 ∧ CleanlyApprox c.unitary (rzQ θ) η := by
  obtain ⟨hm, -, -⟩ := m8_spec η h0 h1
  have hδ0 : 0 < η / 8 := by positivity
  obtain ⟨n, hn, hz⟩ := lemma_2 θ (η / 8) hδ0 (by linarith) (m8 η) hm
  have hml1 : m8 η + 1 ≤ 2 ^ l8 η := Nat.le_pow_clog (by norm_num) _
  have hml : m8 η ≤ 2 ^ l8 η := by omega
  have hcore := core (m := m8 η) (l := l8 η) θ (η / 8) hδ0.le (by linarith) hml1 n hn hz
  refine ⟨cC hml (n 0) (n 0 + n 1) (n 0 + n 1 + n 2), by rw [cC_depth], cC_size hml _ _ _, ?_⟩
  refine ⟨Real.pi, ?_⟩
  rw [show Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 from Complex.exp_pi_mul_I]
  intro ψ
  refine le_trans (hcore ψ) ?_
  gcongr; linarith

noncomputable def Dg (γ : ℝ) : ℕ := ⌈2 / γ⌉₊ + 2
noncomputable def βw (γ η : ℝ) : ℕ := (l8 η + Dg γ - 1) / Dg γ

lemma βw_pos (γ η : ℝ) (h0 : 0 < η) (h1 : η < 1) : 1 ≤ βw γ η := by
  obtain ⟨-, hm1, -⟩ := m8_spec η h0 h1
  have hl1 : 1 ≤ l8 η := Nat.clog_pos (by norm_num) (by omega)
  unfold βw
  rw [Nat.le_div_iff_mul_le (by unfold Dg; omega)]; omega

lemma nSteps_le_Dg (γ η : ℝ) (h0 : 0 < η) (h1 : η < 1) : nSteps (l8 η) (βw γ η) ≤ Dg γ := by
  have hβ := βw_pos γ η h0 h1
  have hD : 2 ≤ Dg γ := by unfold Dg; omega
  unfold nSteps
  have h1' : l8 η ≤ Dg γ * βw γ η := by
    have := Nat.div_add_mod (l8 η + Dg γ - 1) (Dg γ)
    have h2 := Nat.mod_lt (l8 η + Dg γ - 1) (show 0 < Dg γ by omega)
    unfold βw; omega
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  have h1'' : l8 η ≤ βw γ η * Dg γ := by rw [mul_comm]; exact h1'
  omega

/-- uniform wide synthesis -/
lemma synW (γ θ η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    ∃ c : LayeredCircuit (gqacfGateSet (2 ^ βw γ η) (2 ^ βw γ η)) (1 + aTW (m8 η) (l8 η) (βw γ η)),
      c.depth ≤ 220 * Dg γ + 183 ∧
      c.size ≤ 6 * m8 η + 22 * (2 * (2 * m8 η + 15 * 2 ^ l8 η) + 1) + 59 ∧
      CleanlyApprox c.unitary (rzQ θ) η := by
  obtain ⟨hm, -, -⟩ := m8_spec η h0 h1
  have hδ0 : 0 < η / 8 := by positivity
  obtain ⟨n, hn, hz⟩ := lemma_2 θ (η / 8) hδ0 (by linarith) (m8 η) hm
  have hml1 : m8 η + 1 ≤ 2 ^ l8 η := Nat.le_pow_clog (by norm_num) _
  have hml : m8 η ≤ 2 ^ l8 η := by omega
  have hβ := βw_pos γ η h0 h1
  have hcore := coreW (m := m8 η) (l := l8 η) (β := βw γ η) θ (η / 8) hδ0.le (by linarith) hml1 hβ n hn hz
  refine ⟨cCW (m := m8 η) (l := l8 η) (β := βw γ η) hml hβ (n 0) (n 0 + n 1) (n 0 + n 1 + n 2), ?_,
    cCW_size' hml hβ _ _ _, ?_⟩
  · rw [cCW_depth]
    have := nSteps_le_Dg γ η h0 h1
    omega
  · refine ⟨Real.pi, ?_⟩
    rw [show Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 from Complex.exp_pi_mul_I]
    intro ψ
    refine le_trans (hcore ψ) ?_
    gcongr; linarith

end unif

end L3

namespace L3

section goalaux

lemma two_pow_betaG (l D : ℕ) (hD : 1 ≤ D) :
    ((2 : ℝ) ^ ((l + D - 1) / D)) ≤ 2 * ((2 : ℝ) ^ l) ^ ((1 : ℝ) / D) := by
  set β := (l + D - 1) / D
  have hβD : β * D ≤ l + D - 1 := Nat.div_mul_le_self _ _
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hβR : (β : ℝ) ≤ (l : ℝ) / D + 1 := by
    rw [div_add_one hDpos.ne', le_div_iff₀ hDpos]
    have : (β * D : ℕ) ≤ l + D := by omega
    exact_mod_cast this
  rw [← Real.rpow_natCast, ← Real.rpow_natCast 2 l, ← Real.rpow_mul (by norm_num)]
  calc (2 : ℝ) ^ (β : ℝ) ≤ (2 : ℝ) ^ ((l : ℝ) / D + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hβR
    _ = 2 * (2 : ℝ) ^ ((l : ℝ) * (1 / D)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm, mul_one_div]

/-- numeric facts about the parameters at precision `η` -/
lemma par_facts (η : ℝ) (h0 : 0 < η) (h1 : η < 1) :
    1 ≤ m8 η ∧ (m8 η : ℝ) ≤ 6 * precLog η ∧ 2 ^ l8 η < 2 * (m8 η + 1) ∧ 1 ≤ l8 η ∧
      ((2 : ℝ) ^ l8 η) ≤ 14 * precLog η ∧ 1 ≤ precLog η ∧
      (l8 η : ℝ) ≤ Real.logb 2 ((m8 η + 1 : ℕ) : ℝ) + 1 := by
  obtain ⟨-, hm1, hmP⟩ := m8_spec η h0 h1
  have hP1 : 1 ≤ precLog η := by
    rw [precLog, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    rw [le_div_iff₀ h0]; linarith
  have h2l : 2 ^ l8 η < 2 * (m8 η + 1) := two_pow_clog_lt (m8 η + 1) (by omega)
  refine ⟨hm1, hmP, h2l, Nat.clog_pos (by norm_num) (by omega), ?_, hP1, clog_le_logbG _ (by omega)⟩
  have : 2 ^ l8 η ≤ 2 * m8 η + 2 := by omega
  have h' : ((2 ^ l8 η : ℕ) : ℝ) ≤ 2 * (m8 η : ℝ) + 2 := by exact_mod_cast this
  push_cast at h'; linarith

end goalaux

end L3

namespace L3

section goal1sec

lemma logb19 (P : ℝ) (hP : 1 ≤ P) : Real.logb 2 (19 * P) ≤ 5 + Real.logb 2 P := by
  rw [Real.logb_mul (by norm_num) (by linarith)]
  have : Real.logb 2 (19 : ℝ) ≤ 5 := by
    have h32 : Real.logb 2 (32 : ℝ) = 5 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, logb_two_powG]; norm_num
    calc Real.logb 2 (19 : ℝ) ≤ Real.logb 2 32 := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
      _ = 5 := h32
  linarith

lemma goal1 : ∃ C : ℝ, ∀ U ∈ Matrix.unitaryGroup (Qubits 1) ℂ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ a : ℕ, ∃ c : LayeredCircuit htcxGateSet (1 + a),
        CleanlyApprox c.unitary U ε ∧
        (c.depth : ℝ) ≤ C * (1 + Real.logb 2 (precLog ε)) ∧
        (c.size : ℝ) ≤ C * precLog ε ∧ (a : ℝ) ≤ C * precLog ε := by
  obtain ⟨C8, hC8⟩ := gqnc_to_htcx
  have h6 := lemma_6 gqncGateSet (by simp [gqncGateSet]) gqnc_unitary (fun η => aT (m8 η) (l8 η))
    (fun η => 88 * l8 η + 183) (fun η => 94 * m8 η + 176 * 2 ^ l8 η + 81) (fun θ η h0 h1 => syn8 θ η h0 h1)
  refine ⟨30000 * ((C8 : ℝ) + 1), fun U hU ε h0 h1 => ?_⟩
  have he0 : 0 < ε / 3 := by positivity
  have he1 : ε / 3 < 1 := by linarith
  obtain ⟨c, hc, hd, hs⟩ := h6 U hU ε h0 h1
  obtain ⟨c', hu, hd', hs'⟩ := hC8 _ c
  obtain ⟨hm1, hmP, h2l, hl1, h2lP, hP1', hlog⟩ := par_facts (ε / 3) he0 he1
  have hP3 := P_third ε h0 h1
  have hP1 : 1 ≤ precLog ε := by
    rw [precLog, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    rw [le_div_iff₀ h0]; linarith
  refine ⟨aT (m8 (ε / 3)) (l8 (ε / 3)), c', hu ▸ hc, ?_, ?_, ?_⟩
  · have hdep : c'.depth ≤ C8 * (3 * (88 * l8 (ε / 3) + 183) + 2) :=
      le_trans hd' (Nat.mul_le_mul_left _ hd)
    have hdepR : (c'.depth : ℝ) ≤ (C8 : ℝ) * (3 * (88 * (l8 (ε / 3) : ℝ) + 183) + 2) := by exact_mod_cast hdep
    have hm19 : ((m8 (ε / 3) + 1 : ℕ) : ℝ) ≤ 19 * precLog ε := by push_cast; linarith
    have hlm : Real.logb 2 ((m8 (ε / 3) + 1 : ℕ) : ℝ) ≤ Real.logb 2 (19 * precLog ε) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hm19
    have h19 := logb19 (precLog ε) hP1
    have hL0 : 0 ≤ Real.logb 2 (precLog ε) := Real.logb_nonneg (by norm_num) hP1
    have hlR : (l8 (ε / 3) : ℝ) ≤ 6 + Real.logb 2 (precLog ε) := by linarith
    have hC : (0 : ℝ) ≤ C8 := Nat.cast_nonneg _
    calc (c'.depth : ℝ) ≤ (C8 : ℝ) * (3 * (88 * (l8 (ε / 3) : ℝ) + 183) + 2) := hdepR
      _ ≤ (C8 : ℝ) * (3 * (88 * (6 + Real.logb 2 (precLog ε)) + 183) + 2) := by gcongr
      _ ≤ 30000 * ((C8 : ℝ) + 1) * (1 + Real.logb 2 (precLog ε)) := by nlinarith
  · have hsz : c'.size ≤ C8 * (3 * (94 * m8 (ε / 3) + 176 * 2 ^ l8 (ε / 3) + 81) + 2) :=
      le_trans hs' (Nat.mul_le_mul_left _ hs)
    have hszR : (c'.size : ℝ) ≤ (C8 : ℝ) * (3 * (94 * (m8 (ε / 3) : ℝ) + 176 * (2 : ℝ) ^ l8 (ε / 3) + 81) + 2) := by
      exact_mod_cast hsz
    have hC : (0 : ℝ) ≤ C8 := Nat.cast_nonneg _
    have hin : 3 * (94 * (m8 (ε / 3) : ℝ) + 176 * (2 : ℝ) ^ l8 (ε / 3) + 81) + 2 ≤ 27500 * precLog ε := by
      linarith
    calc (c'.size : ℝ) ≤ (C8 : ℝ) * (3 * (94 * (m8 (ε / 3) : ℝ) + 176 * (2 : ℝ) ^ l8 (ε / 3) + 81) + 2) := hszR
      _ ≤ (C8 : ℝ) * (27500 * precLog ε) := by gcongr
      _ ≤ 30000 * ((C8 : ℝ) + 1) * precLog ε := by nlinarith
  · have ha := aT_le (m := m8 (ε / 3)) (l := l8 (ε / 3))
    have haR : ((aT (m8 (ε / 3)) (l8 (ε / 3)) : ℕ) : ℝ) ≤ (m8 (ε / 3) : ℝ) + 8 + 16 * (2 : ℝ) ^ l8 (ε / 3) := by
      exact_mod_cast ha
    have hC : (0 : ℝ) ≤ C8 := Nat.cast_nonneg _
    nlinarith

end goal1sec

end L3

namespace L3

section goal2sec

set_option maxHeartbeats 1000000 in
lemma goal2_num (Cw : ℕ) (γ ε : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (h0 : 0 < ε) (h1 : ε < 1)
    (m l β D dep sz a : ℕ) (hDdef : D = ⌈2 / γ⌉₊ + 2) (hβdef : β = (l + D - 1) / D) (hl1 : 1 ≤ l)
    (hmP : (m : ℝ) ≤ 6 * precLog (ε / 3)) (h2lP : (2 : ℝ) ^ l ≤ 14 * precLog (ε / 3))
    (hP1' : 1 ≤ precLog (ε / 3))
    (hdep : dep ≤ Cw * (3 * (220 * D + 183) + 2))
    (hsz : sz ≤ Cw * (3 * (6 * m + 22 * (2 * (2 * m + 15 * 2 ^ l) + 1) + 59) + 2))
    (ha : a ≤ m + 8 + 4 * (2 * 2 ^ l * (2 + 2 ^ β + 2 ^ β * 2 ^ β))) :
    (((2 ^ β : ℕ) : ℝ) ≤ 100000 * ((Cw : ℝ) + 1) * precLog ε) ∧
    (((2 ^ β : ℕ) : ℝ) ≤ 4000000 * ((Cw : ℝ) + 1) * ((D : ℝ) + 1) * precLog ε ^ (1 / 2 + γ)) ∧
    ((dep : ℝ) ≤ 4000000 * ((Cw : ℝ) + 1) * ((D : ℝ) + 1)) ∧
    ((sz : ℝ) ≤ 100000 * ((Cw : ℝ) + 1) * precLog ε) ∧
    ((a : ℝ) ≤ 4000000 * ((Cw : ℝ) + 1) * ((D : ℝ) + 1) * precLog ε ^ (1 + γ)) := by
  have hP3 := P_third ε h0 h1
  have hP1 : 1 ≤ precLog ε := by
    rw [precLog, show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
    apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
    rw [le_div_iff₀ h0]; linarith
  set P := precLog ε with hP
  set P0 := precLog (ε / 3) with hP0
  have hD2 : 2 ≤ D := by omega
  have hDR : (2 : ℝ) / γ + 2 ≤ D := by
    rw [hDdef]; push_cast
    have := Nat.le_ceil (2 / γ); linarith
  have hDpos : (0 : ℝ) < D := by positivity
  have ht2 : (2 : ℝ) / D ≤ γ := by
    rw [div_le_iff₀ hDpos]
    have : 2 / γ ≤ (D : ℝ) := by linarith
    rw [div_le_iff₀ hγ0] at this; linarith
  have ht1 : (1 : ℝ) / D ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hDpos (by norm_num)]; have : (2 : ℝ) ≤ D := by exact_mod_cast hD2
    linarith
  set t : ℝ := (1 : ℝ) / D with ht
  have ht0 : 0 ≤ t := by positivity
  have hβl : β ≤ l := by
    rw [hβdef]
    apply Nat.div_le_of_le_mul
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hD2
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl1
    have : l + D ≤ D * l + 1 := by rw [hd, hk]; nlinarith [Nat.zero_le (d * k)]
    omega
  have hB0 : ((2 : ℝ) ^ β) ≤ 28 * P0 ^ t := by
    have h1 := two_pow_betaG l D (by omega)
    rw [← hβdef] at h1
    have h2 : ((2 : ℝ) ^ l) ^ t ≤ (14 * P0) ^ t := Real.rpow_le_rpow (by positivity) h2lP ht0
    have h3 : (14 * P0) ^ t = (14 : ℝ) ^ t * P0 ^ t := Real.mul_rpow (by norm_num) (by linarith)
    have h4 : (14 : ℝ) ^ t ≤ 14 := by
      calc (14 : ℝ) ^ t ≤ (14 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 14 := Real.rpow_one _
    have h5 : 0 ≤ P0 ^ t := by positivity
    calc (2 : ℝ) ^ β ≤ 2 * ((2 : ℝ) ^ l) ^ t := h1
      _ ≤ 2 * ((14 : ℝ) ^ t * P0 ^ t) := by rw [← h3]; gcongr
      _ ≤ 2 * (14 * P0 ^ t) := by gcongr
      _ = 28 * P0 ^ t := by ring
  have hP0t : P0 ^ t ≤ 3 * P ^ t := by
    have h1 : P0 ^ t ≤ (3 * P) ^ t := Real.rpow_le_rpow (by linarith) hP3 ht0
    have h2 : (3 * P) ^ t = (3 : ℝ) ^ t * P ^ t := Real.mul_rpow (by norm_num) (by linarith)
    have h3 : (3 : ℝ) ^ t ≤ 3 := by
      calc (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 3 := Real.rpow_one _
    have h4 : 0 ≤ P ^ t := by positivity
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_right h3 h4
    linarith only [h1, this]
  have hPt : P ^ t ≤ P ^ ((1 : ℝ) / 2 + γ) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  have hP0t2 : P0 ^ t * P0 ^ t ≤ P0 ^ γ := by
    rw [← Real.rpow_add (by linarith)]
    have htt : t + t = 2 / (D : ℝ) := by rw [ht]; ring
    exact Real.rpow_le_rpow_of_exponent_le hP1' (by linarith)
  have hP0γ : P0 * P0 ^ γ = P0 ^ (1 + γ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hP0γ1 : 1 ≤ P0 ^ γ := Real.one_le_rpow hP1' hγ0.le
  have hP0le : P0 ^ (1 + γ) ≤ 9 * P ^ (1 + γ) := by
    have h1 : P0 ^ (1 + γ) ≤ (3 * P) ^ (1 + γ) := Real.rpow_le_rpow (by linarith) hP3 (by linarith)
    have h2 : (3 * P) ^ (1 + γ) = (3 : ℝ) ^ (1 + γ) * P ^ (1 + γ) := Real.mul_rpow (by norm_num) (by linarith)
    have h3 : (3 : ℝ) ^ (1 + γ) ≤ 9 := by
      calc (3 : ℝ) ^ (1 + γ) ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 9 := by norm_num
    have h4 : 0 ≤ P ^ (1 + γ) := by positivity
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_right h3 h4
    linarith only [h1, this]
  have hB1 : (1 : ℝ) ≤ (2 : ℝ) ^ β := one_le_pow₀ (by norm_num)
  have hBl : ((2 : ℝ) ^ β) ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hβl
  have hCw0 : (0 : ℝ) ≤ Cw := Nat.cast_nonneg _
  have hD0 : (0 : ℝ) ≤ D := by positivity
  have hCD : (1 : ℝ) ≤ ((Cw : ℝ) + 1) * ((D : ℝ) + 1) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · push_cast
    have h42 : (2 : ℝ) ^ β ≤ 42 * P := by linarith
    have : 42 * P ≤ 100000 * ((Cw : ℝ) + 1) * P := by nlinarith
    linarith
  · push_cast
    have hPg : 0 ≤ P ^ ((1 : ℝ) / 2 + γ) := by positivity
    have h84 : (2 : ℝ) ^ β ≤ 84 * P ^ ((1 : ℝ) / 2 + γ) := by
      have := mul_le_mul_of_nonneg_left hP0t (show (0 : ℝ) ≤ 28 by norm_num)
      have := mul_le_mul_of_nonneg_left hPt (show (0 : ℝ) ≤ 84 by norm_num)
      linarith
    have : 84 * P ^ ((1 : ℝ) / 2 + γ) ≤ 4000000 * ((Cw : ℝ) + 1) * ((D : ℝ) + 1) * P ^ ((1 : ℝ) / 2 + γ) := by
      have := mul_le_mul_of_nonneg_right hCD hPg
      nlinarith
    linarith
  · have hdepR : (dep : ℝ) ≤ (Cw : ℝ) * (3 * (220 * (D : ℝ) + 183) + 2) := by exact_mod_cast hdep
    nlinarith
  · have hszR : (sz : ℝ) ≤ (Cw : ℝ) * (3 * (6 * (m : ℝ) + 22 * (2 * (2 * (m : ℝ) + 15 * (2 : ℝ) ^ l) + 1) + 59) + 2) := by
      exact_mod_cast hsz
    have hin : 3 * (6 * (m : ℝ) + 22 * (2 * (2 * (m : ℝ) + 15 * (2 : ℝ) ^ l) + 1) + 59) + 2 ≤ 90000 * P := by
      linarith
    calc (sz : ℝ) ≤ (Cw : ℝ) * (3 * (6 * (m : ℝ) + 22 * (2 * (2 * (m : ℝ) + 15 * (2 : ℝ) ^ l) + 1) + 59) + 2) := hszR
      _ ≤ (Cw : ℝ) * (90000 * P) := by gcongr
      _ ≤ 100000 * ((Cw : ℝ) + 1) * P := by nlinarith
  · have haR : (a : ℝ) ≤ (m : ℝ) + 8 + 4 * (2 * (2 : ℝ) ^ l * (2 + (2 : ℝ) ^ β +
        (2 : ℝ) ^ β * (2 : ℝ) ^ β)) := by exact_mod_cast ha
    have hBB : (2 : ℝ) ^ β * (2 : ℝ) ^ β ≤ 784 * P0 ^ γ := by
      calc (2 : ℝ) ^ β * (2 : ℝ) ^ β ≤ (28 * P0 ^ t) * (28 * P0 ^ t) := by
            apply mul_le_mul hB0 hB0 (by positivity) (by positivity)
        _ = 784 * (P0 ^ t * P0 ^ t) := by ring
        _ ≤ 784 * P0 ^ γ := by gcongr
    have hBle : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ β * (2 : ℝ) ^ β := by
      have := mul_le_mul_of_nonneg_left hB1 (show (0 : ℝ) ≤ (2 : ℝ) ^ β by positivity)
      linarith only [this]
    have hsum : 2 + (2 : ℝ) ^ β + (2 : ℝ) ^ β * (2 : ℝ) ^ β ≤ 4 * (784 * P0 ^ γ) := by
      linarith only [hBle, hBB, hP0γ1]
    have hprod : 2 * (2 : ℝ) ^ l * (2 + (2 : ℝ) ^ β + (2 : ℝ) ^ β * (2 : ℝ) ^ β) ≤
        2 * (14 * P0) * (4 * (784 * P0 ^ γ)) := by
      apply mul_le_mul (by linarith only [h2lP]) hsum (by positivity) (by positivity)
    have hP1γ : 1 ≤ P0 ^ (1 + γ) := Real.one_le_rpow hP1' (by linarith only [hγ0])
    have hPle : P0 ≤ P0 ^ (1 + γ) := by
      rw [← hP0γ]; exact le_mul_of_one_le_right (by linarith only [hP1']) hP0γ1
    have e1 : 2 * (14 * P0) * (4 * (784 * P0 ^ γ)) = 87808 * P0 ^ (1 + γ) := by rw [← hP0γ]; ring
    have hfin : (a : ℝ) ≤ 351246 * P0 ^ (1 + γ) := by
      linarith only [haR, hprod, e1, hmP, hPle, hP1γ]
    have hPP : 0 ≤ P ^ (1 + γ) := by positivity
    have hfin2 : (a : ℝ) ≤ 351246 * 9 * P ^ (1 + γ) := by linarith only [hfin, hP0le]
    have := mul_le_mul_of_nonneg_right hCD hPP
    nlinarith

set_option maxHeartbeats 1000000 in
lemma goal2 : ∃ C₀ : ℝ, ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ Cγ : ℝ,
      ∀ U ∈ Matrix.unitaryGroup (Qubits 1) ℂ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ a wF wT : ℕ, ∃ c : LayeredCircuit (wideGateSet wF wT) (1 + a),
        (wT : ℝ) ≤ C₀ * precLog ε ∧ (wF : ℝ) ≤ Cγ * precLog ε ^ (1 / 2 + γ) ∧
        CleanlyApprox c.unitary U ε ∧
        (c.depth : ℝ) ≤ Cγ ∧ (c.size : ℝ) ≤ C₀ * precLog ε ∧
        (a : ℝ) ≤ Cγ * precLog ε ^ (1 + γ) := by
  obtain ⟨Cw, hCw⟩ := gqacf_to_wide
  refine ⟨100000 * ((Cw : ℝ) + 1), fun γ hγ0 hγ1 =>
    ⟨4000000 * ((Cw : ℝ) + 1) * ((Dg γ : ℝ) + 1), fun U hU ε h0 h1 => ?_⟩⟩
  have he0 : 0 < ε / 3 := by positivity
  have he1 : ε / 3 < 1 := by linarith
  have hβ := βw_pos γ (ε / 3) he0 he1
  have hT : 2 ≤ 2 ^ βw γ (ε / 3) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hβ
  have hsyn : ∀ θ η : ℝ, 0 < η → η < 1 →
      ∃ c : LayeredCircuit (gqacfGateSet (2 ^ βw γ (ε / 3)) (2 ^ βw γ (ε / 3)))
        (1 + (fun η => if η = ε / 3 then aTW (m8 η) (l8 η) (βw γ η) else aT (m8 η) (l8 η)) η),
        c.depth ≤ (fun η => if η = ε / 3 then 220 * Dg γ + 183 else 88 * l8 η + 183) η ∧
        c.size ≤ (fun η => if η = ε / 3 then 6 * m8 η + 22 * (2 * (2 * m8 η + 15 * 2 ^ l8 η) + 1) + 59
          else 94 * m8 η + 176 * 2 ^ l8 η + 81) η ∧
        CleanlyApprox c.unitary (rzQ θ) η := by
    intro θ η hη0 hη1
    by_cases h : η = ε / 3
    · subst h
      beta_reduce
      rw [if_pos rfl, if_pos rfl, if_pos rfl]
      exact synW γ θ (ε / 3) he0 he1
    · beta_reduce
      rw [if_neg h, if_neg h, if_neg h]
      obtain ⟨c, hd, hs, hc⟩ := syn8 θ η hη0 hη1
      exact ⟨liftLC (gqnc_sub _ _ hT) c, by rw [liftLC_depth]; exact hd, by rw [liftLC_size]; exact hs,
        by rw [liftLC_unitary]; exact hc⟩
  have h6 := lemma_6 (gqacfGateSet (2 ^ βw γ (ε / 3)) (2 ^ βw γ (ε / 3))) (by simp [gqacfGateSet])
    (gqacf_unitary _ _) _ _ _ hsyn
  obtain ⟨c, hc, hd, hs⟩ := h6 U hU ε h0 h1
  obtain ⟨c', hu, hd', hs'⟩ := hCw _ (2 ^ βw γ (ε / 3)) (2 ^ βw γ (ε / 3)) (Or.inl (by omega)) c
  simp only [if_pos rfl] at hd hs
  obtain ⟨hm1, hmP, h2l, hl1, h2lP, hP1', hlog⟩ := par_facts (ε / 3) he0 he1
  have hdep : c'.depth ≤ Cw * (3 * (220 * Dg γ + 183) + 2) := le_trans hd' (Nat.mul_le_mul_left _ hd)
  have hsz : c'.size ≤ Cw * (3 * (6 * m8 (ε / 3) + 22 * (2 * (2 * m8 (ε / 3) + 15 * 2 ^ l8 (ε / 3)) + 1) + 59) + 2) :=
    le_trans hs' (Nat.mul_le_mul_left _ hs)
  have ha := aTW_le (m := m8 (ε / 3)) (l := l8 (ε / 3)) (β := βw γ (ε / 3))
  obtain ⟨n1, n2, n3, n4, n5⟩ := goal2_num Cw γ ε hγ0 hγ1 h0 h1 (m8 (ε / 3)) (l8 (ε / 3)) (βw γ (ε / 3)) (Dg γ)
    c'.depth c'.size (aTW (m8 (ε / 3)) (l8 (ε / 3)) (βw γ (ε / 3))) rfl rfl hl1 hmP h2lP hP1' hdep hsz ha
  refine ⟨_, 2 ^ βw γ (ε / 3), 2 ^ βw γ (ε / 3), c', n1, n2, hu ▸ hc, n3, n4, ?_⟩
  simp only [if_pos rfl]
  exact n5


end goal2sec

end L3

open L3 in
theorem solution :
    (∃ C : ℝ, ∀ U ∈ Matrix.unitaryGroup (Qubits 1) ℂ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ a : ℕ, ∃ c : LayeredCircuit htcxGateSet (1 + a),
        CleanlyApprox c.unitary U ε ∧
        (c.depth : ℝ) ≤ C * (1 + Real.logb 2 (precLog ε)) ∧
        (c.size : ℝ) ≤ C * precLog ε ∧ (a : ℝ) ≤ C * precLog ε) ∧
    (∃ C₀ : ℝ, ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ Cγ : ℝ,
      ∀ U ∈ Matrix.unitaryGroup (Qubits 1) ℂ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ a wF wT : ℕ, ∃ c : LayeredCircuit (wideGateSet wF wT) (1 + a),
        (wT : ℝ) ≤ C₀ * precLog ε ∧ (wF : ℝ) ≤ Cγ * precLog ε ^ (1 / 2 + γ) ∧
        CleanlyApprox c.unitary U ε ∧
        (c.depth : ℝ) ≤ Cγ ∧ (c.size : ℝ) ≤ C₀ * precLog ε ∧
        (a : ℝ) ≤ Cγ * precLog ε ^ (1 + γ)) :=
  ⟨goal1, goal2⟩
