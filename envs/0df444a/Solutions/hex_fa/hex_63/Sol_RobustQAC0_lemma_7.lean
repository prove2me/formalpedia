-- Prove2me | solution 1 for RobustQAC0.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:57:00.587689+00:00
-- url     : https://prove2.me/submissions/c5666aed-81cb-4439-a61e-910d64c83397

import Mathlib
import Definitions.hex_56.hex_f1.Def_RobustQAC0_Circuit

open RobustQAC0
open QAlgorithms

namespace L7

/-! ## Gate actions on vectors -/

lemma circ_unitary_cons {S : Set Gate} {n : ℕ} (g : GateApp S n) (c : Circuit S n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary, List.prod_append]

lemma circ_unitary_append {S : Set Gate} {n : ℕ} (a b : Circuit S n) :
    Circuit.unitary (a ++ b) = Circuit.unitary b * Circuit.unitary a := by
  simp [Circuit.unitary, List.prod_append]

lemma circ_unitary_nil {S : Set Gate} {n : ℕ} :
    Circuit.unitary ([] : Circuit S n) = 1 := rfl

/-- The Toffoli map on basis strings. -/
def tofMap {n : ℕ} (k : ℕ) (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) : Qubits n :=
  Function.update x (w (Fin.last k))
    (xor (x (w (Fin.last k))) (decide (∀ i : Fin k, x (w i.castSucc) = true)))

lemma tofMap_ctrl {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) (i : Fin k) :
    tofMap k w x (w i.castSucc) = x (w i.castSucc) := by
  unfold tofMap
  rw [Function.update_of_ne]
  intro h
  exact (Fin.castSucc_lt_last i).ne (w.injective h)

lemma tofMap_of_not_mem' {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) (a : Fin n)
    (ha : a ≠ w (Fin.last k)) : tofMap k w x a = x a := by
  unfold tofMap; rw [Function.update_of_ne ha]

lemma tofMap_target' {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) :
    tofMap k w x (w (Fin.last k)) =
      xor (x (w (Fin.last k))) (decide (∀ i : Fin k, x (w i.castSucc) = true)) := by
  unfold tofMap; rw [Function.update_self]

lemma tofMap_invol {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) :
    tofMap k w (tofMap k w x) = x := by
  funext a
  by_cases ha : a = w (Fin.last k)
  · subst ha
    rw [tofMap_target', tofMap_target']
    simp only [tofMap_ctrl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  · rw [tofMap_of_not_mem' w _ a ha, tofMap_of_not_mem' w _ a ha]

lemma tofMap_of_not_mem {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) (a : Fin n)
    (ha : a ≠ w (Fin.last k)) : tofMap k w x a = x a := by
  unfold tofMap; rw [Function.update_of_ne ha]

lemma tofMap_target {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (x : Qubits n) :
    tofMap k w x (w (Fin.last k)) =
      xor (x (w (Fin.last k))) (decide (∀ i : Fin k, x (w i.castSucc) = true)) := by
  unfold tofMap; rw [Function.update_self]

/-- The generalized Toffoli gate permutes basis states. -/
lemma mulVec_embedOp_uAND {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (ψ : Qubits n → ℂ)
    (x : Qubits n) :
    (embedOp (uANDMat k) w).mulVec ψ x = ψ (tofMap k w x) := by
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply, uANDMat]
  rw [Finset.sum_eq_single (tofMap k w x)]
  · rw [if_pos, if_pos, one_mul]
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, Function.update_self]
        rw [tofMap_target]
        simp only [tofMap_ctrl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · simp only [Function.comp_apply]
        rw [Function.update_of_ne (Fin.castSucc_lt_last j).ne, Function.comp_apply, tofMap_ctrl]
    · intro a ha
      rw [tofMap_of_not_mem]
      intro h; exact ha ⟨_, h.symm⟩
  · intro z _ hz
    split_ifs with h1 h2
    · exfalso; apply hz
      have hctrl : ∀ i : Fin k, x (w i.castSucc) = z (w i.castSucc) := by
        intro i
        have := congrFun h2 i.castSucc
        simp only [Function.comp_apply] at this
        rw [this, Function.update_of_ne (Fin.castSucc_lt_last i).ne]; rfl
      have htgt : x (w (Fin.last k)) =
          xor (z (w (Fin.last k))) (decide (∀ i : Fin k, z (w i.castSucc) = true)) := by
        have := congrFun h2 (Fin.last k)
        simp only [Function.comp_apply, Function.update_self] at this
        exact this
      have hc : (∀ i : Fin k, z (w i.castSucc) = true) ↔ (∀ i : Fin k, x (w i.castSucc) = true) := by
        simp only [hctrl]
      funext a
      by_cases ha : a = w (Fin.last k)
      · subst ha
        rw [tofMap_target, htgt]
        simp only [hctrl, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [tofMap_of_not_mem w x a ha]
        by_cases hr : a ∈ Set.range w
        · obtain ⟨i, rfl⟩ := hr
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact (hctrl j).symm
          · exact absurd rfl ha
        · exact (h1 a hr).symm
    · simp
    · simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A single-qubit gate on wire `w 0`. -/
lemma mulVec_embedOp_one {n : ℕ} (U : Matrix Bool Bool ℂ) (w : Fin 1 ↪ Fin n) (ψ : Qubits n → ℂ)
    (x : Qubits n) :
    (embedOp (U.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) w).mulVec ψ x =
      U (x (w 0)) false * ψ (Function.update x (w 0) false) +
        U (x (w 0)) true * ψ (Function.update x (w 0) true) := by
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply]
  have hne : Function.update x (w 0) false ≠ Function.update x (w 0) true := by
    intro h; have := congrFun h (w 0); simp at this
  have hrange : ∀ a : Fin n, a ∈ Set.range w ↔ a = w 0 := by
    intro a; constructor
    · rintro ⟨i, rfl⟩; rw [Subsingleton.elim i 0]
    · rintro rfl; exact ⟨0, rfl⟩
  rw [Fintype.sum_eq_add (Function.update x (w 0) false) (Function.update x (w 0) true) hne]
  · rw [if_pos, if_pos]
    · simp [Matrix.submatrix_apply]
    · intro a ha
      rw [hrange] at ha; rw [Function.update_of_ne ha]
    · intro a ha
      rw [hrange] at ha; rw [Function.update_of_ne ha]
  · rintro z ⟨h1, h2⟩
    rw [if_neg]
    · simp
    · intro h
      cases hz : z (w 0)
      · apply h1; funext a
        by_cases ha : a = w 0
        · subst ha; rw [Function.update_self, hz]
        · rw [Function.update_of_ne ha]; exact (h a (by rw [hrange]; exact ha)).symm
      · apply h2; funext a
        by_cases ha : a = w 0
        · subst ha; rw [Function.update_self, hz]
        · rw [Function.update_of_ne ha]; exact (h a (by rw [hrange]; exact ha)).symm

/-! ## Gate applications and layers -/

noncomputable def hApp {n : ℕ} (q : Fin n) : GateApp hToffoliGates n :=
  ⟨Gate.ofMatrix1 hadamard, Set.mem_union_left _ (Set.mem_singleton _),
    ⟨fun _ => q, by intro a b _; exact Subsingleton.elim (α := Fin 1) a b⟩⟩

def tofApp {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (w : Fin (k + 1) ↪ Fin n) : GateApp hToffoliGates n :=
  ⟨uAND k, Set.mem_union_right _ ⟨k, hk, rfl⟩, w⟩

lemma hApp_wires {n : ℕ} (q : Fin n) (i : Fin 1) : (hApp q).wires i = q := rfl

lemma hApp_mulVec {n : ℕ} (q : Fin n) (ψ : Qubits n → ℂ) (x : Qubits n) :
    (embedOp (hApp q).gate.mat (hApp q).wires).mulVec ψ x =
      hadamard (x q) false * ψ (Function.update x q false) +
        hadamard (x q) true * ψ (Function.update x q true) :=
  mulVec_embedOp_one hadamard (hApp q).wires ψ x

lemma tofApp_mulVec {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (w : Fin (k + 1) ↪ Fin n) (ψ : Qubits n → ℂ)
    (x : Qubits n) :
    (embedOp (tofApp k hk w).gate.mat (tofApp k hk w).wires).mulVec ψ x = ψ (tofMap k w x) :=
  mulVec_embedOp_uAND w ψ x

def snocEmb {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin n) (ht : ∀ i, f i ≠ t) : Fin (m + 1) ↪ Fin n :=
  ⟨Fin.snoc (α := fun _ => Fin n) f t, by
    intro a b hab
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl <;>
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab
    · rw [f.injective hab]
    · exact absurd hab (ht a)
    · exact absurd hab.symm (ht b)
    · rfl⟩

lemma snocEmb_last {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin n) (ht : ∀ i, f i ≠ t) :
    snocEmb f t ht (Fin.last m) = t := by
  show Fin.snoc (α := fun _ => Fin n) f t (Fin.last m) = t
  exact Fin.snoc_last (α := fun _ => Fin n) _ _

lemma snocEmb_castSucc {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin n) (ht : ∀ i, f i ≠ t) (i : Fin m) :
    snocEmb f t ht i.castSucc = f i := by
  show Fin.snoc (α := fun _ => Fin n) f t i.castSucc = f i
  exact Fin.snoc_castSucc (α := fun _ => Fin n) _ _ _

lemma snocEmb_range {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin n) (ht : ∀ i, f i ≠ t) (a : Fin n) :
    a ∈ Set.range (snocEmb f t ht) ↔ a = t ∨ ∃ i, f i = a := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · right; exact ⟨i, (snocEmb_castSucc f t ht i).symm⟩
    · left; exact snocEmb_last f t ht
  · rintro (h | ⟨i, rfl⟩)
    · exact ⟨_, (snocEmb_last f t ht).trans h.symm⟩
    · exact ⟨_, snocEmb_castSucc f t ht i⟩

lemma tofMap_snoc {m n : ℕ} (f : Fin m ↪ Fin n) (t : Fin n) (ht : ∀ i, f i ≠ t) (x : Qubits n) :
    tofMap m (snocEmb f t ht) x =
      Function.update x t (xor (x t) (decide (∀ i : Fin m, x (f i) = true))) := by
  unfold tofMap
  simp only [snocEmb_last, snocEmb_castSucc]

def cnotEmb {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  snocEmb ⟨fun _ : Fin 1 => c, by intro a b _; exact Subsingleton.elim a b⟩ t (fun _ => h)

lemma tofMap_cnot {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Qubits n) :
    tofMap 1 (cnotEmb c t h) x = Function.update x t (xor (x t) (x c)) := by
  unfold cnotEmb
  rw [tofMap_snoc]
  simp only [Fin.forall_fin_one]
  congr 2
  cases hc : x c <;> simp

lemma cnotEmb_range {n : ℕ} (c t : Fin n) (h : c ≠ t) (a : Fin n) :
    a ∈ Set.range (cnotEmb c t h) ↔ a = t ∨ a = c := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · right; exact snocEmb_castSucc _ t _ i
    · left; exact snocEmb_last _ t _
  · rintro (h1 | h1)
    · exact ⟨Fin.last 1, (snocEmb_last _ _ _).trans h1.symm⟩
    · exact ⟨(0 : Fin 1).castSucc, (snocEmb_castSucc _ _ _ 0).trans h1.symm⟩

/-- A layer from a nodup list of indices and a gate family with disjoint wires. -/
def mkLayer {n : ℕ} {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → GateApp hToffoliGates n)
    (hd : ∀ a b, a ≠ b → Disjoint (Set.range (f a).wires) (Set.range (f b).wires)) :
    Layer hToffoliGates n :=
  ⟨l.map f, by
    rw [List.pairwise_map]
    exact hl.pairwise_of_forall_ne (fun a _ b _ hab => hd a b hab)⟩

/-! ## Layout -/

abbrev NN (K L : ℕ) : ℕ := K + K * L + K

def sW {K L : ℕ} (j : Fin K) : Fin (NN K L + 1) :=
  Fin.castSucc (Fin.castAdd K (Fin.castAdd (K * L) j))
def bW {K L : ℕ} (j : Fin K) (i : Fin L) : Fin (NN K L + 1) :=
  Fin.castSucc (Fin.castAdd K (Fin.natAdd K (finProdFinEquiv (j, i))))
def gW {K L : ℕ} (j : Fin K) : Fin (NN K L + 1) :=
  Fin.castSucc (Fin.natAdd (K + K * L) j)
def oW (K L : ℕ) : Fin (NN K L + 1) := Fin.last (NN K L)

lemma sW_val {K L : ℕ} (j : Fin K) : (sW (L := L) j).val = j.val := rfl
lemma gW_val {K L : ℕ} (j : Fin K) : (gW (L := L) j).val = K + K * L + j.val := rfl
lemma oW_val (K L : ℕ) : (oW K L).val = K + K * L + K := rfl
lemma bW_val {K L : ℕ} (j : Fin K) (i : Fin L) : (bW j i).val = K + (i.val + L * j.val) := by
  simp [bW, finProdFinEquiv_apply_val]
lemma bW_lt {K L : ℕ} (j : Fin K) (i : Fin L) : i.val + L * j.val < K * L := by
  have := (finProdFinEquiv (j, i)).isLt
  rwa [finProdFinEquiv_apply_val] at this

lemma sW_inj {K L : ℕ} {j j' : Fin K} (h : sW (L := L) j = sW j') : j = j' := by
  apply Fin.ext; have := congrArg Fin.val h; simpa [sW_val] using this
lemma gW_inj {K L : ℕ} {j j' : Fin K} (h : gW (L := L) j = gW j') : j = j' := by
  apply Fin.ext; have := congrArg Fin.val h; simp only [gW_val] at this; omega
lemma bW_inj {K L : ℕ} {j j' : Fin K} {i i' : Fin L} (h : bW j i = bW j' i') : j = j' ∧ i = i' := by
  have h1 : finProdFinEquiv (j, i) = finProdFinEquiv (j', i') := by
    apply Fin.ext; have := congrArg Fin.val h
    simp only [bW_val] at this; simp only [finProdFinEquiv_apply_val]; omega
  have := finProdFinEquiv.injective h1
  simp only [Prod.mk.injEq] at this
  exact this

lemma sW_ne_gW {K L : ℕ} (j j' : Fin K) : sW (L := L) j ≠ gW j' := by
  intro h; have := congrArg Fin.val h; simp only [sW_val, gW_val] at this; omega
lemma sW_ne_bW {K L : ℕ} (j j' : Fin K) (i : Fin L) : sW j ≠ bW j' i := by
  intro h; have := congrArg Fin.val h; simp only [sW_val, bW_val] at this; omega
lemma gW_ne_bW {K L : ℕ} (j j' : Fin K) (i : Fin L) : gW j ≠ bW j' i := by
  intro h; have := congrArg Fin.val h; have := bW_lt j' i
  simp only [gW_val, bW_val] at *; omega
lemma oW_ne_sW {K L : ℕ} (j : Fin K) : oW K L ≠ sW j := by
  intro h; have := congrArg Fin.val h; simp only [sW_val, oW_val] at this; omega
lemma oW_ne_gW {K L : ℕ} (j : Fin K) : oW K L ≠ gW j := by
  intro h; have := congrArg Fin.val h; simp only [gW_val, oW_val] at this; omega
lemma oW_ne_bW {K L : ℕ} (j : Fin K) (i : Fin L) : oW K L ≠ bW j i := by
  intro h; have := congrArg Fin.val h; have := bW_lt j i
  simp only [bW_val, oW_val] at *; omega

/-! ## Hadamard constants -/

noncomputable abbrev sq : ℂ := ((Real.sqrt 2)⁻¹ : ℂ)

lemma had_false (a : Bool) : hadamard a false = sq := by
  cases a <;> simp [hadamard, sq]

lemma had_true (a : Bool) : hadamard a true = if a then -sq else sq := by
  cases a <;> simp [hadamard, sq]

lemma sq_mul_sq : sq * sq = 1 / 2 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  simp only [sq]
  field_simp
  exact h2.symm

/-! ## Hadamards on fresh wires -/

lemma hfresh {n : ℕ} (ws : List (Fin n)) (hws : ws.Nodup) (S : Fin n → Bool)
    (hS : ∀ w ∈ ws, S w = false) (c : ℂ) :
    (Circuit.unitary (ws.map hApp)).mulVec
        (fun x => if (∀ q, S q = false → x q = false) then c else 0) =
      fun x => if (∀ q, S q = false → q ∉ ws → x q = false) then c * sq ^ ws.length else 0 := by
  induction ws generalizing S c with
  | nil =>
    funext x
    simp [circ_unitary_nil, Matrix.one_mulVec]
  | cons w ws ih =>
    rw [List.map_cons, circ_unitary_cons, ← Matrix.mulVec_mulVec]
    have hw : S w = false := hS w (by simp)
    have hnd := List.nodup_cons.1 hws
    have step : (embedOp (hApp w).gate.mat (hApp w).wires).mulVec
        (fun x => if (∀ q, S q = false → x q = false) then c else 0) =
        fun x => if (∀ q, (S q || decide (q = w)) = false → x q = false) then c * sq else 0 := by
      funext x
      rw [hApp_mulVec]
      have h1 : ¬ (∀ q, S q = false → Function.update x w true q = false) := by
        intro h; have := h w hw; simp at this
      rw [if_neg h1, mul_zero, add_zero, had_false]
      by_cases h2 : ∀ q, (S q || decide (q = w)) = false → x q = false
      · rw [if_pos h2, if_pos]
        · ring
        intro q hq
        by_cases hqw : q = w
        · subst hqw; simp
        · rw [Function.update_of_ne hqw]; exact h2 q (by simp [hq, hqw])
      · rw [if_neg h2, if_neg]
        · ring
        intro h; apply h2; intro q hq
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hq
        have := h q hq.1
        rwa [Function.update_of_ne hq.2] at this
    have hS' : ∀ w' ∈ ws, (S w' || decide (w' = w)) = false := by
      intro w' hw'
      have h1 : S w' = false := hS w' (by simp [hw'])
      have h2 : w' ≠ w := by rintro rfl; exact hnd.1 hw'
      simp [h1, h2]
    have ih' := ih hnd.2 (fun q => S q || decide (q = w)) hS' (c * sq)
    rw [step, ih']
    funext x
    have hiff : (∀ q, (S q || decide (q = w)) = false → q ∉ ws → x q = false) ↔
        (∀ q, S q = false → q ∉ w :: ws → x q = false) := by
      simp only [List.mem_cons, not_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · intro h q hq hm; exact h q ⟨hq, hm.1⟩ hm.2
      · intro h q hq hm; exact h q hq.1 ⟨hq.2, hm⟩
    by_cases hc : ∀ q, (S q || decide (q = w)) = false → q ∉ ws → x q = false
    · rw [if_pos hc, if_pos (hiff.1 hc), List.length_cons, pow_succ]; ring
    · rw [if_neg hc, if_neg (fun h => hc (hiff.2 h))]

/-! ## Pair-product states -/

noncomputable def Phi (K L : ℕ) (F : Fin K → Bool → Bool → ℂ) (x : Qubits (NN K L + 1)) : ℂ :=
  (if x (oW K L) = false then sq ^ (K * L) else 0) * ∏ j, F j (x (sW j)) (x (gW j))

lemma Phi_split {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) (x : Qubits (NN K L + 1)) (t : Fin K) :
    Phi K L F x = (if x (oW K L) = false then sq ^ (K * L) else 0) *
      (F t (x (sW t)) (x (gW t)) * ∏ j ∈ Finset.univ.erase t, F j (x (sW j)) (x (gW j))) := by
  unfold Phi
  congr 1
  exact (Finset.mul_prod_erase Finset.univ (fun j => F j (x (sW j)) (x (gW j)))
    (Finset.mem_univ t)).symm

lemma Phi_upd {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) (x : Qubits (NN K L + 1)) (t : Fin K)
    (a b : Bool) :
    Phi K L F (Function.update (Function.update x (sW t) a) (gW t) b) =
      (if x (oW K L) = false then sq ^ (K * L) else 0) *
        (F t a b * ∏ j ∈ Finset.univ.erase t, F j (x (sW j)) (x (gW j))) := by
  rw [Phi_split F _ t]
  have e1 : (Function.update (Function.update x (sW t) a) (gW t) b) (oW K L) = x (oW K L) := by
    rw [Function.update_of_ne (oW_ne_gW t), Function.update_of_ne (oW_ne_sW t)]
  have e2 : (Function.update (Function.update x (sW t) a) (gW t) b) (sW t) = a := by
    rw [Function.update_of_ne (sW_ne_gW t t), Function.update_self]
  have e3 : (Function.update (Function.update x (sW t) a) (gW t) b) (gW t) = b :=
    Function.update_self _ _ _
  rw [e1, e2, e3]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  have hjt : j ≠ t := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne (sW_ne_gW j t), Function.update_of_ne (fun h => hjt (sW_inj h)),
    Function.update_of_ne (fun h => hjt (gW_inj h)), Function.update_of_ne (sW_ne_gW t j).symm]

lemma upd_self_s {K L : ℕ} (x : Qubits (NN K L + 1)) (t : Fin K) (b : Bool) :
    Function.update x (gW t) b = Function.update (Function.update x (sW t) (x (sW t))) (gW t) b := by
  rw [Function.update_eq_self]

lemma upd_self_g {K L : ℕ} (x : Qubits (NN K L + 1)) (t : Fin K) (a : Bool) :
    Function.update x (sW t) a = Function.update (Function.update x (sW t) a) (gW t) (x (gW t)) := by
  have : (Function.update x (sW t) a) (gW t) = x (gW t) :=
    Function.update_of_ne (sW_ne_gW t t).symm a x
  conv_rhs => rw [← this]
  rw [Function.update_eq_self]

def O_sg (G : Bool → Bool → ℂ) : Bool → Bool → ℂ := fun a b => G a (xor b a)
def O_gs (G : Bool → Bool → ℂ) : Bool → Bool → ℂ := fun a b => G (xor a b) b
noncomputable def O_h (G : Bool → Bool → ℂ) : Bool → Bool → ℂ :=
  fun a b => hadamard b false * G a false + hadamard b true * G a true

def cnotSG {K L : ℕ} (t : Fin K) : GateApp hToffoliGates (NN K L + 1) :=
  tofApp 1 le_rfl (cnotEmb (sW t) (gW t) (sW_ne_gW t t))
def cnotGS {K L : ℕ} (t : Fin K) : GateApp hToffoliGates (NN K L + 1) :=
  tofApp 1 le_rfl (cnotEmb (gW t) (sW t) (sW_ne_gW t t).symm)
noncomputable def hG {K L : ℕ} (t : Fin K) : GateApp hToffoliGates (NN K L + 1) := hApp (gW t)

lemma step_sg {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) (t : Fin K) :
    (embedOp (cnotSG (L := L) t).gate.mat (cnotSG t).wires).mulVec (Phi K L F) =
      Phi K L (Function.update F t (O_sg (F t))) := by
  funext x
  unfold cnotSG
  rw [tofApp_mulVec, tofMap_cnot, upd_self_s, Phi_upd, Phi_split _ x t]
  have hrest : ∏ j ∈ Finset.univ.erase t, Function.update F t (O_sg (F t)) j (x (sW j)) (x (gW j)) =
      ∏ j ∈ Finset.univ.erase t, F j (x (sW j)) (x (gW j)) := by
    apply Finset.prod_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  simp only [O_sg]

lemma step_gs {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) (t : Fin K) :
    (embedOp (cnotGS (L := L) t).gate.mat (cnotGS t).wires).mulVec (Phi K L F) =
      Phi K L (Function.update F t (O_gs (F t))) := by
  funext x
  unfold cnotGS
  rw [tofApp_mulVec, tofMap_cnot, upd_self_g, Phi_upd, Phi_split _ x t]
  have hrest : ∏ j ∈ Finset.univ.erase t, Function.update F t (O_gs (F t)) j (x (sW j)) (x (gW j)) =
      ∏ j ∈ Finset.univ.erase t, F j (x (sW j)) (x (gW j)) := by
    apply Finset.prod_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  simp only [O_gs]

lemma step_h {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) (t : Fin K) :
    (embedOp (hG (L := L) t).gate.mat (hG t).wires).mulVec (Phi K L F) =
      Phi K L (Function.update F t (O_h (F t))) := by
  funext x
  unfold hG
  rw [hApp_mulVec, upd_self_s x t false, upd_self_s x t true, Phi_upd, Phi_upd, Phi_split _ x t]
  have hrest : ∏ j ∈ Finset.univ.erase t, Function.update F t (O_h (F t)) j (x (sW j)) (x (gW j)) =
      ∏ j ∈ Finset.univ.erase t, F j (x (sW j)) (x (gW j)) := by
    apply Finset.prod_congr rfl; intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  simp only [O_h]; ring

lemma layer_pairs {K L : ℕ} (gate : Fin K → GateApp hToffoliGates (NN K L + 1))
    (O : (Bool → Bool → ℂ) → (Bool → Bool → ℂ))
    (hstep : ∀ t F, (embedOp (gate t).gate.mat (gate t).wires).mulVec (Phi K L F) =
      Phi K L (Function.update F t (O (F t))))
    (js : List (Fin K)) (hjs : js.Nodup) (F : Fin K → Bool → Bool → ℂ) :
    (Circuit.unitary (js.map gate)).mulVec (Phi K L F) =
      Phi K L (fun j => if j ∈ js then O (F j) else F j) := by
  induction js generalizing F with
  | nil => simp [circ_unitary_nil, Matrix.one_mulVec]
  | cons t js ih =>
    rw [List.map_cons, circ_unitary_cons, ← Matrix.mulVec_mulVec, hstep, ih (List.nodup_cons.1 hjs).2]
    have ht : t ∉ js := (List.nodup_cons.1 hjs).1
    congr 1
    funext j
    by_cases hj : j = t
    · subst hj; simp [ht]
    · simp [hj, Function.update_of_ne hj]

lemma pair_disj {K L : ℕ} (gate : Fin K → GateApp hToffoliGates (NN K L + 1))
    (hsub : ∀ t a, a ∈ Set.range (gate t).wires → a = sW t ∨ a = gW t) :
    ∀ a b, a ≠ b → Disjoint (Set.range (gate a).wires) (Set.range (gate b).wires) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro q hq hq'
  rcases hsub a q hq with h1 | h1 <;> rcases hsub b q hq' with h2 | h2 <;> rw [h1] at h2
  · exact hab (sW_inj h2)
  · exact sW_ne_gW a b h2
  · exact sW_ne_gW b a h2.symm
  · exact hab (gW_inj h2)

lemma cnotSG_sub {K L : ℕ} (t : Fin K) (a : Fin (NN K L + 1)) :
    a ∈ Set.range (cnotSG (L := L) t).wires → a = sW t ∨ a = gW t := by
  intro h
  have := (cnotEmb_range (sW t) (gW t) (sW_ne_gW t t) a).1 h
  tauto

lemma cnotGS_sub {K L : ℕ} (t : Fin K) (a : Fin (NN K L + 1)) :
    a ∈ Set.range (cnotGS (L := L) t).wires → a = sW t ∨ a = gW t := by
  intro h
  have := (cnotEmb_range (gW t) (sW t) (sW_ne_gW t t).symm a).1 h
  tauto

lemma hG_sub {K L : ℕ} (t : Fin K) (a : Fin (NN K L + 1)) :
    a ∈ Set.range (hG (L := L) t).wires → a = sW t ∨ a = gW t := by
  rintro ⟨i, rfl⟩; right; rfl

/-! ## The gadget computation -/

noncomputable def f1 : Bool → Bool → ℂ := fun _ b => if b = false then sq else 0
noncomputable def f6 : Bool → Bool → ℂ := fun _ b => if b = true then sq else 0

lemma isq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := sq_mul_sq

lemma gadget : O_sg (O_h (O_gs (O_h (O_sg f1)))) = f6 := by
  funext a b
  cases a <;> cases b <;> simp [O_sg, O_gs, O_h, f1, f6, had_false, had_true] <;>
    first | ring1 | linear_combination (2 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * isq2

/-! ## Layers -/

def w1 {K L : ℕ} (q : Fin (K + K * L)) : Fin (NN K L + 1) := Fin.castSucc (Fin.castAdd K q)

def ws1 (K L : ℕ) : List (Fin (NN K L + 1)) := (List.finRange (K + K * L)).map w1

lemma ws1_nodup (K L : ℕ) : (ws1 K L).Nodup := by
  apply List.Nodup.map _ (List.nodup_finRange _)
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [w1] using this

lemma mem_ws1 {K L : ℕ} (q : Fin (NN K L + 1)) : q ∈ ws1 K L ↔ q.val < K + K * L := by
  unfold ws1
  rw [List.mem_map]
  constructor
  · rintro ⟨a, _, rfl⟩; simp [w1]
  · intro h; exact ⟨⟨q.val, h⟩, List.mem_finRange _, Fin.ext (by simp [w1])⟩

noncomputable def layer1 (K L : ℕ) : Layer hToffoliGates (NN K L + 1) :=
  mkLayer (ws1 K L) (ws1_nodup K L) hApp (by
    intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨i', h⟩
    exact hab h.symm)

def layerSG (K L : ℕ) : Layer hToffoliGates (NN K L + 1) :=
  mkLayer (List.finRange K) (List.nodup_finRange K) cnotSG (pair_disj _ cnotSG_sub)
def layerGS (K L : ℕ) : Layer hToffoliGates (NN K L + 1) :=
  mkLayer (List.finRange K) (List.nodup_finRange K) cnotGS (pair_disj _ cnotGS_sub)
noncomputable def layerH (K L : ℕ) : Layer hToffoliGates (NN K L + 1) :=
  mkLayer (List.finRange K) (List.nodup_finRange K) hG (pair_disj _ hG_sub)

def blkEmb {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) (j : Fin K) :
    Fin (r j) ↪ Fin (NN K L + 1) :=
  ⟨fun i => bW j (Fin.castLE (hr j) i), by
    intro a b h
    exact Fin.castLE_injective _ (bW_inj h).2⟩

def tofBlk {K L : ℕ} (r : Fin K → ℕ) (hr1 : ∀ j, 1 ≤ r j) (hr : ∀ j, r j ≤ L) (j : Fin K) :
    GateApp hToffoliGates (NN K L + 1) :=
  tofApp (r j) (hr1 j) (snocEmb (blkEmb r hr j) (gW j) (fun i => (gW_ne_bW j j _).symm))

def gEmb {K L : ℕ} : Fin K ↪ Fin (NN K L + 1) := ⟨gW, fun _ _ h => gW_inj h⟩

def tofFin {K L : ℕ} (hK : 1 ≤ K) : GateApp hToffoliGates (NN K L + 1) :=
  tofApp K hK (snocEmb gEmb (oW K L) (fun j => (oW_ne_gW j).symm))

def layer7 {K L : ℕ} (r : Fin K → ℕ) (hr1 : ∀ j, 1 ≤ r j) (hr : ∀ j, r j ≤ L) :
    Layer hToffoliGates (NN K L + 1) :=
  mkLayer (List.finRange K) (List.nodup_finRange K) (tofBlk r hr1 hr) (by
    intro a b hab
    rw [Set.disjoint_left]
    intro q hq hq'
    have h1 := (snocEmb_range (blkEmb r hr a) (gW a) (fun i => (gW_ne_bW a a _).symm) q).1 hq
    have h2 := (snocEmb_range (blkEmb r hr b) (gW b) (fun i => (gW_ne_bW b b _).symm) q).1 hq'
    rcases h1 with h1 | ⟨i, h1⟩ <;> rcases h2 with h2 | ⟨i', h2⟩
    · exact hab (gW_inj (h1.symm.trans h2))
    · exact gW_ne_bW a b _ (h1.symm.trans h2.symm)
    · exact gW_ne_bW b a _ (h2.symm.trans h1.symm)
    · exact hab (bW_inj (h1.trans h2.symm)).1)

def layer8 {K L : ℕ} (hK : 1 ≤ K) : Layer hToffoliGates (NN K L + 1) :=
  mkLayer [()] (List.nodup_singleton _) (fun _ => tofFin hK) (by
    intro a b hab; exact absurd (Subsingleton.elim a b) hab)

noncomputable def circ (K L : ℕ) (r : Fin K → ℕ) (hK : 1 ≤ K) (hr1 : ∀ j, 1 ≤ r j)
    (hr : ∀ j, r j ≤ L) : LCircuit hToffoliGates (NN K L + 1) :=
  [layer1 K L, layerSG K L, layerH K L, layerGS K L, layerH K L, layerSG K L,
    layer7 r hr1 hr, layer8 hK]

lemma circ_depth (K L : ℕ) (r : Fin K → ℕ) (hK : 1 ≤ K) (hr1 : ∀ j, 1 ≤ r j)
    (hr : ∀ j, r j ≤ L) : (circ K L r hK hr1 hr).depth = 8 := rfl

lemma circ_gateCount (K L : ℕ) (r : Fin K → ℕ) (hK : 1 ≤ K) (hr1 : ∀ j, 1 ≤ r j)
    (hr : ∀ j, r j ≤ L) : (circ K L r hK hr1 hr).gateCount = (K + K * L) + 6 * K + 1 := by
  simp [circ, LCircuit.gateCount, layer1, layerSG, layerH, layerGS, layer7, layer8, mkLayer, ws1]
  ring

/-! ## Running the circuit -/

lemma lc_unitary_cons {G : Set Gate} {n : ℕ} (l : Layer G n) (C : LCircuit G n) :
    LCircuit.unitary (l :: C) = LCircuit.unitary C * Circuit.unitary l.gates := by
  simp only [LCircuit.unitary, List.map_cons, List.flatten_cons, circ_unitary_append]

lemma lc_unitary_nil {G : Set Gate} {n : ℕ} : LCircuit.unitary ([] : LCircuit G n) = 1 := rfl

lemma e0_eq (n : ℕ) : WithLp.ofLp (zeroKet n) =
    fun x => if (∀ q, (fun _ : Fin n => false) q = false → x q = false) then (1 : ℂ) else 0 := by
  funext x
  have h : (∀ q, (fun _ : Fin n => false) q = false → x q = false) ↔ x = fun _ => false := by
    constructor
    · intro h; funext q; exact h q rfl
    · intro h q _; rw [h]
  rw [if_congr h rfl rfl]
  simp [zeroKet, ket]

lemma cond_ws1 {K L : ℕ} (x : Qubits (NN K L + 1)) :
    (∀ q, (fun _ : Fin (NN K L + 1) => false) q = false → q ∉ ws1 K L → x q = false) ↔
      (x (oW K L) = false ∧ ∀ j, x (gW j) = false) := by
  simp only [mem_ws1, not_lt, forall_const]
  constructor
  · intro h
    refine ⟨h _ (by simp [oW_val]), fun j => h _ (by simp [gW_val])⟩
  · rintro ⟨h1, h2⟩ q hq
    by_cases hq' : q.val = K + K * L + K
    · have : q = oW K L := Fin.ext (by rw [hq', oW_val])
      rw [this]; exact h1
    · have hlt : q.val - (K + K * L) < K := by
        have := q.isLt; simp only [NN] at this; omega
      have : q = gW ⟨q.val - (K + K * L), hlt⟩ := Fin.ext (by simp only [gW_val]; omega)
      rw [this]; exact h2 _

lemma prod_ite_f {K : ℕ} (P : Fin K → Prop) [DecidablePred P] (c : ℂ) :
    (∏ j, if P j then c else 0) = if (∀ j, P j) then c ^ K else 0 := by
  rw [Finset.prod_ite_zero]
  simp

lemma v1_eq (K L : ℕ) :
    (Circuit.unitary (layer1 K L).gates).mulVec (WithLp.ofLp (zeroKet (NN K L + 1))) =
      Phi K L (fun _ => f1) := by
  rw [e0_eq]
  show (Circuit.unitary ((ws1 K L).map hApp)).mulVec _ = _
  rw [hfresh (ws1 K L) (ws1_nodup K L) (fun _ => false) (fun _ _ => rfl) 1]
  funext x
  unfold Phi f1
  rw [prod_ite_f (fun j => x (gW j) = false) sq]
  have hlen : (ws1 K L).length = K + K * L := by simp [ws1]
  rw [hlen]
  by_cases hc : x (oW K L) = false ∧ ∀ j, x (gW j) = false
  · rw [if_pos ((cond_ws1 x).2 hc), if_pos hc.1, if_pos hc.2, pow_add]; ring
  · rw [if_neg (fun h => hc ((cond_ws1 x).1 h))]
    by_cases h1 : x (oW K L) = false
    · rw [if_pos h1, if_neg (fun h2 => hc ⟨h1, h2⟩), mul_zero]
    · rw [if_neg h1, zero_mul]

lemma layerSG_act {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) :
    (Circuit.unitary (layerSG K L).gates).mulVec (Phi K L F) = Phi K L (fun j => O_sg (F j)) := by
  show (Circuit.unitary ((List.finRange K).map cnotSG)).mulVec _ = _
  rw [layer_pairs cnotSG O_sg (fun t F => step_sg F t) (List.finRange K) (List.nodup_finRange K) F]
  simp [List.mem_finRange]

lemma layerGS_act {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) :
    (Circuit.unitary (layerGS K L).gates).mulVec (Phi K L F) = Phi K L (fun j => O_gs (F j)) := by
  show (Circuit.unitary ((List.finRange K).map cnotGS)).mulVec _ = _
  rw [layer_pairs cnotGS O_gs (fun t F => step_gs F t) (List.finRange K) (List.nodup_finRange K) F]
  simp [List.mem_finRange]

lemma layerH_act {K L : ℕ} (F : Fin K → Bool → Bool → ℂ) :
    (Circuit.unitary (layerH K L).gates).mulVec (Phi K L F) = Phi K L (fun j => O_h (F j)) := by
  show (Circuit.unitary ((List.finRange K).map hG)).mulVec _ = _
  rw [layer_pairs hG O_h (fun t F => step_h F t) (List.finRange K) (List.nodup_finRange K) F]
  simp [List.mem_finRange]

/-! ## Probabilities -/

noncomputable def pE {n : ℕ} (v : Qubits n → ℂ) (E : Qubits n → Bool) : ℝ :=
  ∑ z, if E z = true then ‖v z‖ ^ 2 else 0

lemma probEvent_eq {n : ℕ} (v : Qubits (n + 1) → ℂ) :
    probEvent (WithLp.toLp 2 v : EuclideanSpace ℂ (Qubits (n + 1))) (fun z => z (Fin.last n) = true) =
      pE v (fun z => z (Fin.last n)) := by
  unfold probEvent pE prob
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro z _
  simp [ket, EuclideanSpace.inner_single_left]

lemma pE_tof {n k : ℕ} (w : Fin (k + 1) ↪ Fin n) (v : Qubits n → ℂ) (E : Qubits n → Bool) :
    pE ((embedOp (uANDMat k) w).mulVec v) E = pE v (fun z => E (tofMap k w z)) := by
  unfold pE
  have hinv : Function.Involutive (tofMap k w) := tofMap_invol w
  conv_lhs => rw [← Equiv.sum_comp hinv.toPerm]
  apply Finset.sum_congr rfl; intro z _
  simp only [Function.Involutive.coe_toPerm, mulVec_embedOp_uAND, hinv z]

def Tmap {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) (js : List (Fin K))
    (z : Qubits (NN K L + 1)) : Qubits (NN K L + 1) :=
  js.foldl (fun z j => tofMap (r j) (snocEmb (blkEmb r hr j) (gW j)
    (fun i => (gW_ne_bW j j _).symm)) z) z

lemma pE_layer7 {K L : ℕ} (r : Fin K → ℕ) (hr1 : ∀ j, 1 ≤ r j) (hr : ∀ j, r j ≤ L)
    (js : List (Fin K)) (v : Qubits (NN K L + 1) → ℂ) (E : Qubits (NN K L + 1) → Bool) :
    pE ((Circuit.unitary (js.map (tofBlk r hr1 hr))).mulVec v) E =
      pE v (fun z => E (Tmap r hr js z)) := by
  induction js generalizing v E with
  | nil => simp [circ_unitary_nil, Matrix.one_mulVec, Tmap]
  | cons t js ih =>
    rw [List.map_cons, circ_unitary_cons, ← Matrix.mulVec_mulVec, ih]
    unfold tofBlk
    exact pE_tof _ v _

def Ablk {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) (j : Fin K) (z : Qubits (NN K L + 1)) :
    Bool :=
  decide (∀ i : Fin (r j), z (bW j (Fin.castLE (hr j) i)) = true)

lemma Tmap_spec {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) (js : List (Fin K))
    (hjs : js.Nodup) (z : Qubits (NN K L + 1)) :
    (∀ q, (∀ j, q ≠ gW j) → Tmap r hr js z q = z q) ∧
      (∀ j, Tmap r hr js z (gW j) =
        if j ∈ js then xor (z (gW j)) (Ablk r hr j z) else z (gW j)) := by
  induction js generalizing z with
  | nil => exact ⟨fun _ _ => rfl, fun _ => by simp [Tmap]⟩
  | cons t js ih =>
    have hnd := List.nodup_cons.1 hjs
    have hstep : Tmap r hr (t :: js) z = Tmap r hr js
        (Function.update z (gW t) (xor (z (gW t)) (Ablk r hr t z))) := by
      simp only [Tmap, List.foldl_cons]
      congr 1
      exact tofMap_snoc _ _ _ z
    rw [hstep]
    obtain ⟨ih1, ih2⟩ := ih hnd.2 (Function.update z (gW t) (xor (z (gW t)) (Ablk r hr t z)))
    have hA : ∀ j, Ablk r hr j (Function.update z (gW t) (xor (z (gW t)) (Ablk r hr t z))) =
        Ablk r hr j z := by
      intro j
      unfold Ablk
      congr 1
      apply propext
      constructor <;> intro h i <;> have := h i <;>
        rwa [Function.update_of_ne (gW_ne_bW t j _).symm] at *
    refine ⟨fun q hq => ?_, fun j => ?_⟩
    · rw [ih1 q hq, Function.update_of_ne (hq t)]
    · rw [ih2 j, hA j]
      by_cases hjt : j = t
      · subst hjt
        simp [hnd.1]
      · rw [Function.update_of_ne (fun h => hjt (gW_inj h))]
        simp [hjt]

/-! ## Counting -/

def appEquiv (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m + n) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd n i), fun i => z (Fin.natAdd m i))
  left_inv p := by
    rcases p with ⟨u, v⟩
    simp only [Fin.append_left, Fin.append_right]
  right_inv z := Fin.append_castAdd_natAdd

lemma sum_app (m n : ℕ) (f : (Fin (m + n) → Bool) → ℝ) :
    ∑ z, f z = ∑ u, ∑ v, f (Fin.append u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (appEquiv m n) _ _ (fun p => rfl)).symm

lemma sum_v1 (R : Prop) [Decidable R] :
    ∑ v : Fin 1 → Bool, (if v 0 = false ∧ R then (1 : ℝ) else 0) = if R then 1 else 0 := by
  rw [Fintype.sum_eq_single (fun _ => false)]
  · simp
  · intro v hv
    have : v 0 = true := by
      cases h : v 0
      · exfalso; apply hv; funext i; rw [Subsingleton.elim i 0, h]
      · rfl
    simp [this]

lemma sum_g {K : ℕ} (R : Prop) [Decidable R] :
    ∑ g : Fin K → Bool, (if (∀ j, g j = true) ∧ R then (1 : ℝ) else 0) = if R then 1 else 0 := by
  rw [Fintype.sum_eq_single (fun _ => true)]
  · simp
  · intro g hg
    have : ¬ ∀ j, g j = true := fun h => hg (funext h)
    simp [this]

lemma sum_all_true (L r : ℕ) (h : r ≤ L) :
    ∑ b : Fin L → Bool, (if (∀ i : Fin r, b (Fin.castLE h i) = true) then (1 : ℝ) else 0) =
      2 ^ (L - r) := by
  have hprod : ∀ b : Fin L → Bool, (if (∀ i : Fin r, b (Fin.castLE h i) = true) then (1 : ℝ) else 0) =
      ∏ i' : Fin L, (if i'.val < r then (if b i' = true then (1 : ℝ) else 0) else 1) := by
    intro b
    by_cases hP : ∀ i : Fin r, b (Fin.castLE h i) = true
    · rw [if_pos hP]
      symm
      apply Finset.prod_eq_one
      intro i' _
      split_ifs with h1 h2
      · rfl
      · exact absurd (hP ⟨i'.val, h1⟩) (by simpa [Fin.castLE] using h2)
      · rfl
    · rw [if_neg hP]
      simp only [not_forall] at hP
      obtain ⟨i, hi⟩ := hP
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE h i))
      have : (Fin.castLE h i).val < r := by simp
      rw [if_pos this, if_neg hi]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i' : Fin L) (c : Bool) =>
    if i'.val < r then (if c = true then (1 : ℝ) else 0) else 1)]
  have : ∀ i' : Fin L, (∑ c : Bool, if i'.val < r then (if c = true then (1 : ℝ) else 0) else 1) =
      if i'.val < r then 1 else 2 := by
    intro i'
    by_cases h1 : i'.val < r <;> simp [h1, Fintype.sum_bool] <;> norm_num
  simp_rw [this]
  rw [Fin.prod_univ_eq_prod_range (fun i => if i < r then (1 : ℝ) else 2) L,
    ← Finset.prod_range_mul_prod_Ico _ h]
  rw [Finset.prod_eq_one (fun i hi => by simp [Finset.mem_range.1 hi]), one_mul]
  rw [Finset.prod_congr rfl (fun i hi => by
    rw [if_neg (by simp [Finset.mem_Ico] at hi; omega)]), Finset.prod_const, Nat.card_Ico]

lemma sum_blk (L r : ℕ) (h : r ≤ L) :
    ∑ b : Fin L → Bool,
        (if decide (∀ i : Fin r, b (Fin.castLE h i) = true) = false then (1 : ℝ) else 0) =
      2 ^ L - 2 ^ (L - r) := by
  have : ∀ b : Fin L → Bool,
      (if decide (∀ i : Fin r, b (Fin.castLE h i) = true) = false then (1 : ℝ) else 0) =
        1 - (if (∀ i : Fin r, b (Fin.castLE h i) = true) then (1 : ℝ) else 0) := by
    intro b
    by_cases hP : ∀ i : Fin r, b (Fin.castLE h i) = true <;> simp [hP]
  simp_rw [this]
  rw [Finset.sum_sub_distrib, sum_all_true L r h]
  simp

def bEquiv (K L : ℕ) : (Fin K → Fin L → Bool) ≃ (Fin (K * L) → Bool) :=
  (Equiv.curry (Fin K) (Fin L) Bool).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

lemma bEquiv_apply (K L : ℕ) (B : Fin K → Fin L → Bool) (j : Fin K) (i : Fin L) :
    bEquiv K L B (finProdFinEquiv (j, i)) = B j i := by
  simp [bEquiv, Equiv.arrowCongr_apply]

lemma sum_bv {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) :
    ∑ bv : Fin (K * L) → Bool,
      (if (∀ j, decide (∀ i : Fin (r j), bv (finProdFinEquiv (j, Fin.castLE (hr j) i)) = true) =
        false) then (1 : ℝ) else 0) = ∏ j, (2 ^ L - 2 ^ (L - r j)) := by
  rw [← Fintype.sum_equiv (bEquiv K L) (fun B => if (∀ j, decide (∀ i : Fin (r j),
    bEquiv K L B (finProdFinEquiv (j, Fin.castLE (hr j) i)) = true) = false) then (1 : ℝ) else 0) _
    (fun B => rfl)]
  simp_rw [bEquiv_apply]
  have hpt : ∀ B : Fin K → Fin L → Bool,
      (if (∀ j, decide (∀ i : Fin (r j), B j (Fin.castLE (hr j) i) = true) = false) then
        (1 : ℝ) else 0) =
      ∏ j, (if decide (∀ i : Fin (r j), B j (Fin.castLE (hr j) i) = true) = false then
        (1 : ℝ) else 0) := by
    intro B
    by_cases hall : ∀ j, decide (∀ i : Fin (r j), B j (Fin.castLE (hr j) i) = true) = false
    · rw [if_pos hall]; symm; apply Finset.prod_eq_one; intro j _; rw [if_pos (hall j)]
    · rw [if_neg hall]; symm
      simp only [not_forall] at hall
      obtain ⟨j, hj⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  rw [Finset.sum_congr rfl (fun B _ => hpt B)]
  rw [← Fintype.prod_sum (fun (j : Fin K) (b : Fin L → Bool) =>
    if decide (∀ i : Fin (r j), b (Fin.castLE (hr j) i) = true) = false then (1 : ℝ) else 0)]
  apply Finset.prod_congr rfl
  intro j _
  exact sum_blk L (r j) (hr j)

/-! ## The acceptance probability -/

lemma app_oW {K L : ℕ} (u : Fin (NN K L) → Bool) (v : Fin 1 → Bool) :
    Fin.append u v (oW K L) = v 0 := by
  have : oW K L = Fin.natAdd (NN K L) (0 : Fin 1) := Fin.ext (by simp [oW_val])
  rw [this, Fin.append_right]

lemma app_gW {K L : ℕ} (sv : Fin K → Bool) (bv : Fin (K * L) → Bool) (g : Fin K → Bool)
    (v : Fin 1 → Bool) (j : Fin K) :
    Fin.append (Fin.append (Fin.append sv bv) g) v (gW j) = g j := by
  show Fin.append (Fin.append (Fin.append sv bv) g) v (Fin.castAdd 1 (Fin.natAdd (K + K * L) j)) = _
  rw [Fin.append_left, Fin.append_right]

lemma app_bW {K L : ℕ} (sv : Fin K → Bool) (bv : Fin (K * L) → Bool) (g : Fin K → Bool)
    (v : Fin 1 → Bool) (j : Fin K) (i : Fin L) :
    Fin.append (Fin.append (Fin.append sv bv) g) v (bW j i) = bv (finProdFinEquiv (j, i)) := by
  show Fin.append (Fin.append (Fin.append sv bv) g) v
    (Fin.castAdd 1 (Fin.castAdd K (Fin.natAdd K (finProdFinEquiv (j, i))))) = _
  rw [Fin.append_left, Fin.append_left, Fin.append_right]

lemma count_eq {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) :
    ∑ z : Qubits (NN K L + 1), (if (z (oW K L) = false ∧ (∀ j, z (gW j) = true) ∧
      ∀ j, Ablk r hr j z = false) then (1 : ℝ) else 0) = 2 ^ K * ∏ j, (2 ^ L - 2 ^ (L - r j)) := by
  rw [sum_app (NN K L) 1, sum_app (K + K * L) K, sum_app K (K * L)]
  simp only [Ablk, app_bW, app_gW]
  simp only [app_oW]
  simp only [sum_v1, sum_g, sum_bv]
  simp

lemma norm_sq_pow (n : ℕ) : ‖sq ^ n‖ ^ 2 = (1 / 2 : ℝ) ^ n := by
  have h1 : ‖sq‖ = (Real.sqrt 2)⁻¹ := by
    simp only [sq, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [norm_pow, h1, ← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma final_eval {K L : ℕ} (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L)
    (h8 : ∀ j, (gEmb (L := L)) j ≠ oW K L) :
    pE (Phi K L (fun _ => f6))
      (fun z => tofMap K (snocEmb gEmb (oW K L) h8) (Tmap r hr (List.finRange K) z)
        (Fin.last (NN K L))) = (1 / 2 : ℝ) ^ (K * L + K) * (2 ^ K * ∏ j, (2 ^ L - 2 ^ (L - r j))) := by
  rw [← count_eq r hr, Finset.mul_sum]
  unfold pE
  apply Finset.sum_congr rfl
  intro z _
  obtain ⟨hT1, hT2⟩ := Tmap_spec r hr (List.finRange K) (List.nodup_finRange K) z
  have hlast : tofMap K (snocEmb gEmb (oW K L) h8) (Tmap r hr (List.finRange K) z) (Fin.last (NN K L)) =
      xor (z (oW K L)) (decide (∀ j, xor (z (gW j)) (Ablk r hr j z) = true)) := by
    rw [tofMap_snoc]
    show Function.update _ (oW K L) _ (oW K L) = _
    rw [Function.update_self, hT1 _ (fun j => oW_ne_gW j)]
    congr 1
    show decide (∀ j, Tmap r hr (List.finRange K) z (gW j) = true) = _
    simp only [hT2, List.mem_finRange, if_true]
  beta_reduce
  rw [hlast]
  have hPhi : Phi K L (fun _ => f6) z = (if z (oW K L) = false then sq ^ (K * L) else 0) *
      (if (∀ j, z (gW j) = true) then sq ^ K else 0) := by
    unfold Phi f6
    rw [prod_ite_f (fun j => z (gW j) = true) sq]
  rw [hPhi]
  by_cases h1 : z (oW K L) = false
  · by_cases h2 : ∀ j, z (gW j) = true
    · rw [if_pos h1, if_pos h2, ← pow_add, norm_sq_pow, h1]
      have hE : (false ^^ decide (∀ j, (z (gW j) ^^ Ablk r hr j z) = true)) =
          decide (∀ j, Ablk r hr j z = false) := by
        simp [h2]
      rw [hE]
      by_cases h3 : ∀ j, Ablk r hr j z = false
      · rw [if_pos (decide_eq_true h3), if_pos ⟨rfl, h2, h3⟩]; ring
      · rw [if_neg (by simpa using h3), if_neg (fun h => h3 h.2.2)]; ring
    · rw [if_neg h2, mul_zero, norm_zero]
      rw [if_neg (show ¬(z (oW K L) = false ∧ (∀ j, z (gW j) = true) ∧
        ∀ j, Ablk r hr j z = false) from fun h => h2 h.2.1)]
      simp
  · rw [if_neg h1, zero_mul, norm_zero]
    rw [if_neg (show ¬(z (oW K L) = false ∧ (∀ j, z (gW j) = true) ∧
      ∀ j, Ablk r hr j z = false) from fun h => h1 h.1)]
    simp

lemma v6_eq (K L : ℕ) :
    (Circuit.unitary (layerSG K L).gates).mulVec ((Circuit.unitary (layerH K L).gates).mulVec
      ((Circuit.unitary (layerGS K L).gates).mulVec ((Circuit.unitary (layerH K L).gates).mulVec
        ((Circuit.unitary (layerSG K L).gates).mulVec ((Circuit.unitary (layer1 K L).gates).mulVec
          (WithLp.ofLp (zeroKet (NN K L + 1)))))))) = Phi K L (fun _ => f6) := by
  rw [v1_eq, layerSG_act, layerH_act, layerGS_act, layerH_act, layerSG_act, ← gadget]

lemma layer8_unitary {K L : ℕ} (hK : 1 ≤ K) :
    Circuit.unitary (layer8 (L := L) hK).gates =
      embedOp (uANDMat K) (snocEmb gEmb (oW K L) (fun j => (oW_ne_gW j).symm)) := by
  show Circuit.unitary [tofFin hK] = _
  rw [circ_unitary_cons, circ_unitary_nil, one_mul]
  rfl

lemma blk_arith (L r : ℕ) (h : r ≤ L) : (1 / 2 : ℝ) ^ L * (2 ^ L - 2 ^ (L - r)) = 1 - (1 / 2) ^ r := by
  have h2 : (2 : ℝ) ^ L = 2 ^ (L - r) * 2 ^ r := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [one_div_pow, one_div_pow, h2]
  have h3 : (0 : ℝ) < 2 ^ (L - r) := by positivity
  have h4 : (0 : ℝ) < 2 ^ r := by positivity
  field_simp

lemma total_arith (K L : ℕ) (r : Fin K → ℕ) (hr : ∀ j, r j ≤ L) :
    (1 / 2 : ℝ) ^ (K * L + K) * (2 ^ K * ∏ j, (2 ^ L - 2 ^ (L - r j))) =
      ∏ j, (1 - (1 / 2 : ℝ) ^ (r j)) := by
  have h1 : (1 / 2 : ℝ) ^ (K * L + K) * 2 ^ K = ∏ _j : Fin K, (1 / 2 : ℝ) ^ L := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, pow_add, mul_assoc,
      ← mul_pow]
    norm_num
    ring
  rw [← mul_assoc, h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => blk_arith L (r j) (hr j))

theorem prob_circ (K L : ℕ) (r : Fin K → ℕ) (hK : 1 ≤ K) (hr1 : ∀ j, 1 ≤ r j)
    (hr : ∀ j, r j ≤ L) :
    probEvent (act (circ K L r hK hr1 hr).unitary (zeroKet (NN K L + 1)))
      (fun z => z (Fin.last (NN K L)) = true) = ∏ j, (1 - (1 / 2 : ℝ) ^ (r j)) := by
  show probEvent (WithLp.toLp 2 ((circ K L r hK hr1 hr).unitary.mulVec
    (WithLp.ofLp (zeroKet (NN K L + 1))))) _ = _
  rw [probEvent_eq]
  simp only [circ, lc_unitary_cons, lc_unitary_nil, one_mul]
  simp only [← Matrix.mulVec_mulVec]
  rw [v6_eq, layer8_unitary, pE_tof]
  show pE ((Circuit.unitary ((List.finRange K).map (tofBlk r hr1 hr))).mulVec _) _ = _
  rw [pE_layer7]
  rw [← total_arith K L r hr]
  exact final_eval r hr (fun j => (oW_ne_gW j).symm)

/-! ## The greedy choice of the register sizes (proof of Lemma 7, p. 10-11) -/

lemma greedy_aux (p δ : ℝ) (hp0 : 0 ≤ p) (L : ℕ) (hL : 1 ≤ (2 : ℝ) ^ L * δ) :
    ∀ n : ℕ, ∀ P : ℝ, p ≤ P → P ≤ 1 → P - p ≤ 2 ^ n * δ →
      ∃ rs : List ℕ, rs.length ≤ n ∧ (∀ x ∈ rs, 1 ≤ x ∧ x ≤ L) ∧
        p ≤ P * (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod ∧
        P * (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod ≤ p + δ := by
  have hhalfL : (1 / 2 : ℝ) ^ L ≤ δ := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]; linarith [mul_comm ((2 : ℝ) ^ L) δ]
  intro n
  induction n with
  | zero =>
    intro P hpP _ hgap
    refine ⟨[], by simp, by simp, by simpa using hpP, ?_⟩
    simp only [List.map_nil, List.prod_nil, mul_one]
    simp only [pow_zero, one_mul] at hgap
    linarith
  | succ n ih =>
    intro P hpP hP1 hgap
    by_cases hsmall : P - p ≤ δ
    · refine ⟨[], by simp, by simp, by simpa using hpP, ?_⟩
      simp only [List.map_nil, List.prod_nil, mul_one]
      linarith
    have hsmall' : δ < P - p := lt_of_not_ge hsmall
    have hP0 : 0 ≤ P := le_trans hp0 hpP
    have hh0 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
    have hL1 : 1 ≤ L := by
      rcases Nat.eq_zero_or_pos L with h | h
      · exfalso
        rw [h, pow_zero, one_mul] at hL
        linarith
      · exact h
    have hLp : p ≤ (1 - (1 / 2 : ℝ) ^ L) * P := by
      have : (1 / 2 : ℝ) ^ L * P ≤ (1 / 2) ^ L := by nlinarith
      nlinarith
    have hex : ∃ r : ℕ, 1 ≤ r ∧ p ≤ (1 - (1 / 2 : ℝ) ^ r) * P := ⟨L, hL1, hLp⟩
    classical
    have hr1 : 1 ≤ Nat.find hex := (Nat.find_spec hex).1
    have hrp : p ≤ (1 - (1 / 2 : ℝ) ^ (Nat.find hex)) * P := (Nat.find_spec hex).2
    have hrL : Nat.find hex ≤ L := Nat.find_min' hex ⟨hL1, hLp⟩
    set r := Nat.find hex with hrdef
    have hhalf : (1 - (1 / 2 : ℝ) ^ r) * P - p ≤ (P - p) / 2 := by
      by_cases hr_eq : r = 1
      · rw [hr_eq]; linarith
      · have hmin : ¬ (1 ≤ r - 1 ∧ p ≤ (1 - (1 / 2 : ℝ) ^ (r - 1)) * P) :=
          Nat.find_min hex (by omega)
        have hmin' : (1 - (1 / 2 : ℝ) ^ (r - 1)) * P < p := by
          by_contra hc
          exact hmin ⟨by omega, le_of_not_gt hc⟩
        have hm : (1 / 2 : ℝ) ^ r = (1 / 2) ^ (r - 1) * (1 / 2) := by
          rw [← pow_succ]; congr 1; omega
        have key : (1 - (1 / 2 : ℝ) ^ r) * P - p =
            ((1 - (1 / 2) ^ (r - 1)) * P - p) / 2 + (P - p) / 2 := by
          rw [hm]; ring
        rw [key]; linarith
    have hP'1 : (1 - (1 / 2 : ℝ) ^ r) * P ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2) ^ r := by positivity
      nlinarith
    have hgap' : (1 - (1 / 2 : ℝ) ^ r) * P - p ≤ 2 ^ n * δ := by
      rw [pow_succ] at hgap; linarith
    obtain ⟨rs, hlen, hmem, hlo, hhi⟩ := ih ((1 - (1 / 2 : ℝ) ^ r) * P) hrp hP'1 hgap'
    refine ⟨r :: rs, by simp; omega, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact ⟨hr1, hrL⟩
      · exact hmem x h
    · simp only [List.map_cons, List.prod_cons]
      calc p ≤ (1 - (1 / 2 : ℝ) ^ r) * P * (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod := hlo
        _ = P * ((1 - (1 / 2 : ℝ) ^ r) * (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod) := by ring
    · simp only [List.map_cons, List.prod_cons]
      calc P * ((1 - (1 / 2 : ℝ) ^ r) * (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod)
          = (1 - (1 / 2 : ℝ) ^ r) * P * (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod := by ring
        _ ≤ p + δ := hhi

lemma greedy (p δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) (hL : 1 ≤ (2 : ℝ) ^ L * δ) :
    ∃ rs : List ℕ, rs.length ≤ L ∧ (∀ x ∈ rs, 1 ≤ x ∧ x ≤ L) ∧
      p ≤ (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod ∧
      (rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x)).prod ≤ p + δ := by
  obtain ⟨rs, h1, h2, h3, h4⟩ := greedy_aux p δ hp0 L hL L 1 hp1 le_rfl (by linarith)
  exact ⟨rs, h1, h2, by simpa using h3, by simpa using h4⟩

end L7

open L7

theorem solution :
    ∃ c D : ℕ, ∀ p δ : ℝ, 0 ≤ p → p ≤ 1 → 0 < δ → δ < 1 / 2 →
      ∃ (r : ℕ) (W : LCircuit hToffoliGates (r + 1)),
        r ≤ c * ⌈Real.logb 2 (1 / δ)⌉₊ ^ 2 ∧
        W.gateCount ≤ c * ⌈Real.logb 2 (1 / δ)⌉₊ ^ 2 ∧
        W.depth ≤ D ∧
        |probEvent (act W.unitary (zeroKet (r + 1))) (fun z => z (Fin.last r) = true) - p| ≤ δ := by
  refine ⟨8, 8, ?_⟩
  intro p δ hp0 hp1 hδ hδ2
  set L := ⌈Real.logb 2 (1 / δ)⌉₊ with hLdef
  have hL2 : 2 ≤ L := by
    have h1 : (1 : ℝ) < Real.logb 2 (1 / δ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_one,
        lt_div_iff₀ hδ]
      linarith
    have h2 : 1 < L := Nat.lt_ceil.2 (by exact_mod_cast h1)
    omega
  have hLδ : 1 ≤ (2 : ℝ) ^ L * δ := by
    have h1 : Real.logb 2 (1 / δ) ≤ L := Nat.le_ceil _
    have h2 : 1 / δ ≤ (2 : ℝ) ^ L := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)] at h1
      rwa [Real.rpow_natCast] at h1
    rw [div_le_iff₀ hδ] at h2; linarith
  have hhalfL : (1 / 2 : ℝ) ^ L ≤ δ := by
    rw [one_div_pow, div_le_iff₀ (by positivity)]; linarith [mul_comm ((2 : ℝ) ^ L) δ]
  obtain ⟨rs, hlen, hmem, hlo, hhi⟩ := greedy p δ hp0 hp1 L hLδ
  by_cases hrs : rs = []
  · subst hrs
    simp only [List.map_nil, List.prod_nil] at hhi
    refine ⟨NN 1 L, circ 1 L (fun _ => L) le_rfl (fun _ => by omega) (fun _ => le_rfl),
      ?_, ?_, ?_, ?_⟩
    · simp only [NN]; nlinarith
    · rw [circ_gateCount]; nlinarith
    · rw [circ_depth]
    · rw [prob_circ]
      simp only [Finset.univ_unique, Finset.prod_singleton]
      have h0 : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
      rw [abs_le]; constructor <;> linarith
  · have hK : 1 ≤ rs.length := List.length_pos_iff.2 hrs
    refine ⟨NN rs.length L, circ rs.length L (fun j => rs.get j) hK
      (fun j => (hmem _ (List.get_mem _ _)).1) (fun j => (hmem _ (List.get_mem _ _)).2),
      ?_, ?_, ?_, ?_⟩
    · simp only [NN]; nlinarith
    · rw [circ_gateCount]; nlinarith
    · rw [circ_depth]
    · rw [prob_circ]
      have hl : List.ofFn (fun j : Fin rs.length => 1 - (1 / 2 : ℝ) ^ (rs.get j)) =
          rs.map (fun x => 1 - (1 / 2 : ℝ) ^ x) := by
        apply List.ext_get <;> simp
      rw [← List.prod_ofFn, hl, abs_le]
      constructor <;> linarith
