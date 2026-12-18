-- Prove2me | solution 1 for CoupledLayerCodes.tcn_em_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:25:36.903399+00:00
-- url     : https://prove2.me/submissions/ea235023-10a3-440b-9047-e27e77f85375

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

open Classical
open CoupledLayerCodes

private lemma zmod2_int_even (n : ℤ) : (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_cast
  exact even_iff_two_dvd.symm

private lemma zmod2_int_odd (n : ℤ) : (n : ZMod 2) ≠ 0 ↔ Odd n := by
  rw [ne_eq, zmod2_int_even, Int.not_even_iff_odd]

private lemma emCliff_zpar_even (g : Multiplicative ℤ) (hg : Even (Multiplicative.toAdd g)) :
    emCliff zpar g = LinearEquiv.refl (ZMod 2) Pauli1 := by
  have h1 : Multiplicative.toAdd (zpar g) = ((Multiplicative.toAdd g : ℤ) : ZMod 2) := rfl
  have h2 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) = 0 := (zmod2_int_even _).mpr hg
  simp only [emCliff, hadPow, h1, h2, ↓reduceIte]

private lemma emCliff_zpar_odd (g : Multiplicative ℤ) (hg : Odd (Multiplicative.toAdd g)) :
    emCliff zpar g = hadamard := by
  have h1 : Multiplicative.toAdd (zpar g) = ((Multiplicative.toAdd g : ℤ) : ZMod 2) := rfl
  have h2 : ((Multiplicative.toAdd g : ℤ) : ZMod 2) ≠ 0 := (zmod2_int_odd _).mpr hg
  simp only [emCliff, hadPow, h1, h2, ↓reduceIte]

private lemma ising2X_isValid : ising2X.IsValid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c; rcases c with e | v <;> simp [ising2X]
  · intro c c'
    rcases c with e | v <;> rcases c' with e' | v' <;> simp [ising2X, Finsupp.single_apply]
    split_ifs <;> simp_all <;> omega
  · intro c c' hc
    rcases c with e | v <;> rcases c' with e' | v' <;> simp_all [ising2X]
  · intro c
    ext q
    rcases c with e | v
    · simp only [lin, ising2X, map_add, Finsupp.linearCombination_single, one_smul,
        Finsupp.add_apply, Finsupp.zero_apply, add_zero]
    · simp [lin, ising2X]

private lemma isingZ_isValid (n : ℕ) : (isingZ n).IsValid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c; rcases c with v | k <;> simp [isingZ]
  · intro c c'
    rcases c with v | k <;> rcases c' with v' | k' <;> simp [isingZ]
    · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Sum.inl.injEq, Sum.inr.injEq]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> first | (exfalso; omega) | rfl
  · intro c c' hc
    rcases c with v | k <;> rcases c' with v' | k' <;> simp_all [isingZ]
  · intro c
    ext q
    rcases c with v | k
    · simp only [lin, isingZ, map_sum, Finsupp.linearCombination_single, one_smul,
        Finsupp.finsetSum_apply, Finsupp.zero_apply, Finset.sum_const_zero]
    · simp [lin, isingZ]

private lemma mapDomain_prod_fst {C1 C2 : Type*} (f : C1 →₀ ZMod 2) (y1 : C2) (x2 : C1) (y2 : C2) :
    Finsupp.mapDomain (fun x => (x, y1)) f (x2, y2) = if y1 = y2 then f x2 else 0 := by
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun a b hab => congrArg Prod.fst hab) f x2
  · exact Finsupp.mapDomain_notin_range f (x2, y2) (by rintro ⟨x, hx⟩; exact h (congrArg Prod.snd hx))

private lemma mapDomain_prod_snd {C1 C2 : Type*} (g : C2 →₀ ZMod 2) (x1 : C1) (x2 : C1) (y2 : C2) :
    Finsupp.mapDomain (fun y => (x1, y)) g (x2, y2) = if x1 = x2 then g y2 else 0 := by
  split_ifs with h
  · subst h
    exact Finsupp.mapDomain_apply (fun a b hab => congrArg Prod.snd hab) g y2
  · exact Finsupp.mapDomain_notin_range g (x2, y2) (by rintro ⟨y, hy⟩; exact h (congrArg Prod.fst hy))

private lemma tensor_isValid {C1 C2 : Type*} (K1 : CellCx C1) (K2 : CellCx C2)
    (h1 : K1.IsValid) (h2 : K2.IsValid)
    (hdeg : ∀ x y, K1.deg x + K2.deg y = -1 ∨ K1.deg x + K2.deg y = 0 ∨ K1.deg x + K2.deg y = 1) :
    (K1.tensor K2).IsValid := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y⟩; exact hdeg x y
  · rintro ⟨x1, y1⟩ ⟨x2, y2⟩
    simp only [CellCx.tensor, Finsupp.add_apply, mapDomain_prod_fst, mapDomain_prod_snd]
    rw [h1.2.1 x1 x2, h2.2.1 y1 y2, eq_comm (a := y1) (b := y2), eq_comm (a := x1) (b := x2)]
  · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hc
    simp only [CellCx.tensor, Finsupp.add_apply, mapDomain_prod_fst, mapDomain_prod_snd] at hc ⊢
    by_cases hy : y1 = y2 <;> by_cases hx : x1 = x2
    · subst hy; subst hx
      simp only [↓reduceIte] at hc
      have h10 : K1.cob x1 x1 = 0 := by
        by_contra hne
        have := h1.2.2.1 x1 x1 hne
        omega
      have h20 : K2.cob y1 y1 = 0 := by
        by_contra hne
        have := h2.2.2.1 y1 y1 hne
        omega
      rw [h10, h20, add_zero] at hc
      exact absurd rfl hc
    · subst hy
      simp only [↓reduceIte, if_neg hx, add_zero] at hc
      have := h1.2.2.1 x1 x2 hc
      omega
    · subst hx
      simp only [if_neg hy, ↓reduceIte, zero_add] at hc
      have := h2.2.2.1 y1 y2 hc
      omega
    · simp only [if_neg hy, if_neg hx, add_zero] at hc
      exact absurd rfl hc
  · rintro ⟨x1, y1⟩
    ext ⟨x2, y2⟩
    simp only [lin, Finsupp.linearCombination_apply, CellCx.tensor, Finsupp.zero_apply]
    rw [Finsupp.sum_add_index'
      (h := fun (i : C1 × C2) (a : ZMod 2) =>
        a • (Finsupp.mapDomain (fun x => (x, i.2)) (K1.cob i.1) +
          Finsupp.mapDomain (fun y => (i.1, y)) (K2.cob i.2)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rw [Finsupp.sum_mapDomain_index
      (h := fun (i : C1 × C2) (a : ZMod 2) =>
        a • (Finsupp.mapDomain (fun x => (x, i.2)) (K1.cob i.1) +
          Finsupp.mapDomain (fun y => (i.1, y)) (K2.cob i.2)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rw [Finsupp.sum_mapDomain_index
      (h := fun (i : C1 × C2) (a : ZMod 2) =>
        a • (Finsupp.mapDomain (fun x => (x, i.2)) (K1.cob i.1) +
          Finsupp.mapDomain (fun y => (i.1, y)) (K2.cob i.2)))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    simp only [Finsupp.add_apply, Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    simp only [mapDomain_prod_fst, mapDomain_prod_snd, mul_add]
    rw [Finsupp.sum_add, Finsupp.sum_add]
    have hA1 : (K1.cob x1).sum (fun x a => a * if y1 = y2 then K1.cob x x2 else 0) = 0 := by
      split_ifs with hy
      · have h0 := congrArg (fun f => f x2) (h1.2.2.2 x1)
        simpa [lin, Finsupp.linearCombination_apply, Finsupp.sum_apply, smul_eq_mul] using h0
      · simp
    have hA2 : (K1.cob x1).sum (fun x a => a * if x = x2 then K2.cob y1 y2 else 0) =
        K1.cob x1 x2 * K2.cob y1 y2 := by
      simp only [Finsupp.sum]
      by_cases hx2 : x2 ∈ (K1.cob x1).support
      · rw [Finset.sum_eq_single x2]
        · simp
        · intro x _ hne; simp [hne]
        · intro hnx; exact absurd hx2 hnx
      · rw [Finsupp.notMem_support_iff.mp hx2, zero_mul]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : x ≠ x2 := fun heq => hx2 (heq ▸ hx)
        simp [hne]
    have hB1 : (K2.cob y1).sum (fun y b => b * if y = y2 then K1.cob x1 x2 else 0) =
        K2.cob y1 y2 * K1.cob x1 x2 := by
      simp only [Finsupp.sum]
      by_cases hy2 : y2 ∈ (K2.cob y1).support
      · rw [Finset.sum_eq_single y2]
        · simp
        · intro y _ hne; simp [hne]
        · intro hny; exact absurd hy2 hny
      · rw [Finsupp.notMem_support_iff.mp hy2, zero_mul]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : y ≠ y2 := fun heq => hy2 (heq ▸ hy)
        simp [hne]
    have hB2 : (K2.cob y1).sum (fun y b => b * if x1 = x2 then K2.cob y y2 else 0) = 0 := by
      split_ifs with hx
      · have h0 := congrArg (fun f => f y2) (h2.2.2.2 y1)
        simpa [lin, Finsupp.linearCombination_apply, Finsupp.sum_apply, smul_eq_mul] using h0
      · simp
    rw [hA1, hA2, hB1, hB2, zero_add, add_zero, mul_comm (K2.cob y1 y2)]
    exact CharTwo.add_self_eq_zero _

private lemma tcN_isValid (n : ℕ) : (tcN n).IsValid := by
  refine tensor_isValid ising2X (isingZ n) ising2X_isValid (isingZ_isValid n) ?_
  intro x y
  rcases x with _ | _ <;> rcases y with _ | _ <;> simp [ising2X, isingZ]

private def shift1 (k : ℤ) : ℤ ⊕ ℤ → ℤ ⊕ ℤ
  | .inl x => .inl (x + k)
  | .inr x => .inr (x + k)

private def shiftTN (n : ℕ) (k : ℤ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) :=
  (shift1 k p.1, shift1 (k * n) p.2)

private def tcNAct (n : ℕ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) (g : Multiplicative ℤ) :
    (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) :=
  let m := Multiplicative.toAdd g
  if m % 2 = 0 then shiftTN n (m / 2) p else shiftTN n (m / 2) (tcNGen n p)

private lemma shiftTN_zero (n : ℕ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) : shiftTN n 0 p = p := by
  rcases p with ⟨x | x, y | y⟩ <;> simp [shiftTN, shift1]

private lemma shiftTN_add (n : ℕ) (a b : ℤ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    shiftTN n a (shiftTN n b p) = shiftTN n (a + b) p := by
  rcases p with ⟨x | x, y | y⟩ <;> simp [shiftTN, shift1, add_mul] <;> ring_nf <;> simp

private lemma tcNGen_shiftTN (n : ℕ) (k : ℤ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    tcNGen n (shiftTN n k p) = shiftTN n k (tcNGen n p) := by
  rcases p with ⟨x | x, y | y⟩ <;> simp [shiftTN, shift1, tcNGen] <;> ring_nf <;> simp

private lemma tcNGen_tcNGen (n : ℕ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    tcNGen n (tcNGen n p) = shiftTN n 1 p := by
  rcases p with ⟨x | x, y | y⟩ <;> simp [shiftTN, shift1, tcNGen]

private lemma shiftTN_inj (n : ℕ) (k : ℤ) : Function.Injective (shiftTN n k) := by
  intro a b hab
  rcases a with ⟨x1 | x1, y1 | y1⟩ <;> rcases b with ⟨x2 | x2, y2 | y2⟩ <;>
    simp [shiftTN, shift1] at hab ⊢ <;> omega

private lemma tcNGen_inj (n : ℕ) : Function.Injective (tcNGen n) := by
  intro a b hab
  rcases a with ⟨x1 | x1, y1 | y1⟩ <;> rcases b with ⟨x2 | x2, y2 | y2⟩ <;>
    simp [tcNGen] at hab ⊢ <;> omega

private def tcNGenInv (n : ℕ) : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) → (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)
  | (.inl e1, .inr e2) => (.inr e1, .inl e2)
  | (.inr v1, .inl v2) => (.inl (v1 - 1), .inr (v2 - n))
  | (.inr v1, .inr e2) => (.inl (v1 - 1), .inl e2)
  | (.inl e1, .inl v2) => (.inr e1, .inr (v2 - n))

private lemma tcNGen_left_inv (n : ℕ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    tcNGenInv n (tcNGen n p) = p := by
  rcases p with ⟨x | x, y | y⟩ <;> simp [tcNGen, tcNGenInv]

private lemma tcNGen_right_inv (n : ℕ) (p : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    tcNGen n (tcNGenInv n p) = p := by
  rcases p with ⟨x | x, y | y⟩ <;> simp [tcNGen, tcNGenInv]

private lemma tcN_stab_shiftTN (n : ℕ) (k : ℤ) (c : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    (tcN n).stab (shiftTN n k c) = relabel (shiftTN n k) ((tcN n).stab c) := by
  refine Finsupp.ext fun q => ?_
  have hinj := shiftTN_inj n k
  have hinv : ∃ q0, shiftTN n k q0 = q := by
    refine ⟨shiftTN n (-k) q, ?_⟩
    rw [shiftTN_add, add_neg_cancel, shiftTN_zero]
  rcases hinv with ⟨q0, rfl⟩
  simp only [relabel, Finsupp.mapDomain_apply hinj]
  have hdeg : (tcN n).deg (shiftTN n k c) = (tcN n).deg c := by
    rcases c with ⟨x | x, y | y⟩ <;> simp [tcN, CellCx.tensor, ising2X, isingZ, shiftTN, shift1]
  have hcob : (tcN n).cob (shiftTN n k c) (shiftTN n k q0) = (tcN n).cob c q0 := by
    rcases c with ⟨x1 | x1, y1 | y1⟩ <;> rcases q0 with ⟨x2 | x2, y2 | y2⟩ <;>
      simp only [tcN, CellCx.tensor, shiftTN, shift1, mapDomain_prod_fst, mapDomain_prod_snd,
        ising2X, isingZ, Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply,
        Finsupp.finsetSum_apply, Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, ite_self, add_zero, zero_add]
    all_goals
      simp only [show ∀ a b : ℤ, a + k = b + k ↔ a = b by intros; omega,
        show ∀ a b : ℤ, a + k * ↑n = b + k * ↑n ↔ a = b by intros; omega]
      split_ifs <;>
        first
        | rfl
        | (exfalso; omega)
        | (refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> first | (exfalso; omega) | rfl)
  have hbd : (tcN n).bd (shiftTN n k c) (shiftTN n k q0) = (tcN n).bd c q0 := by
    rcases c with ⟨x1 | x1, y1 | y1⟩ <;> rcases q0 with ⟨x2 | x2, y2 | y2⟩ <;>
      simp only [tcN, CellCx.tensor, shiftTN, shift1, mapDomain_prod_fst, mapDomain_prod_snd,
        ising2X, isingZ, Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply,
        Finsupp.finsetSum_apply, Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, ↓reduceIte, ite_self, add_zero, zero_add]
    all_goals
      simp only [show ∀ a b : ℤ, a + k = b + k ↔ a = b by intros; omega,
        show ∀ a b : ℤ, a + k * ↑n = b + k * ↑n ↔ a = b by intros; omega]
      split_ifs <;>
        first
        | rfl
        | (exfalso; omega)
        | (refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> first | (exfalso; omega) | rfl)
  simp only [CellCx.stab, hdeg]
  split_ifs
  · simp [Xop, ofType, hcob]
  · simp [Zop, ofType, hbd]
  · rfl

private lemma tcN_stab_tcNGen (n : ℕ) (c : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) :
    (tcN n).stab (tcNGen n c) = permute (tcNGen n) hadamard ((tcN n).stab c) := by
  refine Finsupp.ext fun q => ?_
  have hq : q = tcNGen n (tcNGenInv n q) := (tcNGen_right_inv n q).symm
  rw [hq]
  set q0 := tcNGenInv n q
  simp only [permute, Finsupp.mapDomain_apply (tcNGen_inj n), Finsupp.mapRange_apply]
  rcases c with ⟨e1 | v1, v2 | k2⟩
  · -- (.inl e1, .inl v2) : deg -1 -> tcNGen = (.inr (e1+1), .inr v2) : deg 1
    have hdeg1 : (tcN n).deg (.inl e1, .inl v2) = -1 := by
      simp [tcN, CellCx.tensor, ising2X, isingZ]
    have hdeg2 : (tcN n).deg (tcNGen n (.inl e1, .inl v2)) = 1 := by
      simp [tcNGen, tcN, CellCx.tensor, ising2X, isingZ]
    have hbd_cob : (tcN n).bd (tcNGen n (.inl e1, .inl v2)) (tcNGen n q0) =
        (tcN n).cob (.inl e1, .inl v2) q0 := by
      rcases q0 with ⟨e2 | v2', v3 | k3⟩ <;>
        simp only [tcNGen, tcN, CellCx.tensor, mapDomain_prod_fst, mapDomain_prod_snd,
          ising2X, isingZ, Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply,
          Finsupp.finsetSum_apply, Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte, ite_self, add_zero, zero_add]
      · by_cases he : e1 = e2
        · simp only [he, ↓reduceIte, add_zero, zero_add]
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          split_ifs <;> first | (exfalso; omega) | rfl
        · have he1 : e1 + 1 ≠ e2 + 1 := by omega
          simp only [he, he1, ↓reduceIte]
      · by_cases hv : v2 = v3
        · simp only [hv, ↓reduceIte, add_zero, zero_add]
          have hsub : e1 + 1 - 1 = e1 := by ring
          rw [hsub, add_comm]
        · simp only [hv, ↓reduceIte]
    simp only [CellCx.stab, hdeg1, hdeg2, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
    simp only [Zop, Xop, ofType, Finsupp.mapRange_apply, hbd_cob]
    rw [map_smul]; rfl
  · -- (.inl e1, .inr k2) : deg 0 -> tcNGen = (.inr (e1+1), .inl (k2+n)) : deg 0
    simp [CellCx.stab, tcNGen, tcN, CellCx.tensor, ising2X, isingZ]
  · -- (.inr v1, .inl v2) : deg 0 -> tcNGen = (.inl v1, .inr v2) : deg 0
    simp [CellCx.stab, tcNGen, tcN, CellCx.tensor, ising2X, isingZ]
  · -- (.inr v1, .inr k2) : deg 1 -> tcNGen = (.inl v1, .inl (k2+n)) : deg -1
    have hdeg1 : (tcN n).deg (.inr v1, .inr k2) = 1 := by
      simp [tcN, CellCx.tensor, ising2X, isingZ]
    have hdeg2 : (tcN n).deg (tcNGen n (.inr v1, .inr k2)) = -1 := by
      simp [tcNGen, tcN, CellCx.tensor, ising2X, isingZ]
    have hcob_bd : (tcN n).cob (tcNGen n (.inr v1, .inr k2)) (tcNGen n q0) =
        (tcN n).bd (.inr v1, .inr k2) q0 := by
      rcases q0 with ⟨e2 | v2', v3 | k3⟩ <;>
        simp only [tcNGen, tcN, CellCx.tensor, mapDomain_prod_fst, mapDomain_prod_snd,
          ising2X, isingZ, Finsupp.add_apply, Finsupp.zero_apply, Finsupp.single_apply,
          Finsupp.finsetSum_apply, Finset.sum_const_zero, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ↓reduceIte, ite_self, add_zero, zero_add]
      · by_cases hk : k2 = k3
        · simp only [hk, ↓reduceIte, add_zero, zero_add]
          split_ifs <;> first | (exfalso; omega) | ring
        · have hkn : k2 + (n : ℤ) ≠ k3 + (n : ℤ) := by omega
          simp only [hk, hkn, ↓reduceIte]
      · by_cases hv : v1 = v2'
        · simp only [hv, ↓reduceIte, add_zero, zero_add]
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          split_ifs <;> first | (exfalso; omega) | rfl
        · simp only [hv, ↓reduceIte]
    simp only [CellCx.stab, hdeg1, hdeg2, show (1 : ℤ) ≠ -1 by decide, ↓reduceIte]
    simp only [Zop, Xop, ofType, Finsupp.mapRange_apply, hcob_bd]
    rw [map_smul]; rfl

private lemma tcN_isEmSymR (n : ℕ) : IsEmSymR (tcN n) (tcNAct n) zpar := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x; simp [tcNAct, shiftTN_zero]
  · intro x g h
    simp only [tcNAct]
    set m1 := Multiplicative.toAdd g
    set m2 := Multiplicative.toAdd h
    have hm : Multiplicative.toAdd (g * h) = m1 + m2 := rfl
    rw [hm]
    rcases Int.emod_two_eq_zero_or_one m1 with h1 | h1 <;>
    rcases Int.emod_two_eq_zero_or_one m2 with h2 | h2
    · have hsum_mod : (m1 + m2) % 2 = 0 := by omega
      have hsum_div : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by omega
      simp [h1, h2, hsum_mod, hsum_div, shiftTN_add, add_comm]
    · have hsum_mod : (m1 + m2) % 2 = 1 := by omega
      have hsum_div : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by omega
      simp [h1, h2, hsum_mod, hsum_div, tcNGen_shiftTN, shiftTN_add, add_comm]
    · have hsum_mod : (m1 + m2) % 2 = 1 := by omega
      have hsum_div : (m1 + m2) / 2 = m1 / 2 + m2 / 2 := by omega
      simp [h1, h2, hsum_mod, hsum_div, shiftTN_add, add_comm]
    · have hsum_mod : (m1 + m2) % 2 = 0 := by omega
      have hsum_div : (m1 + m2) / 2 = m1 / 2 + m2 / 2 + 1 := by omega
      simp only [h1, h2, one_ne_zero, ↓reduceIte, hsum_mod, hsum_div]
      rw [tcNGen_shiftTN, tcNGen_tcNGen, shiftTN_add, shiftTN_add]
      congr 1; omega
  · intro x g hx
    simp only [tcNAct] at hx
    set m := Multiplicative.toAdd g
    have hm0 : m = 0 := by
      split_ifs at hx with hm
      · rcases x with ⟨a | a, b | b⟩ <;>
          simp [shiftTN, shift1] at hx <;> omega
      · rcases x with ⟨a | a, b | b⟩ <;>
          simp [shiftTN, shift1, tcNGen] at hx
    exact Multiplicative.toAdd.injective hm0
  · intro c g
    have hz : gpar zpar g = ((Multiplicative.toAdd g : ℤ) : ZMod 2) := rfl
    simp only [tcNAct, hz]
    rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd g) with hm | hm
    · have hev : Even (Multiplicative.toAdd g) := Int.even_iff.mpr hm
      rw [if_pos hm, if_pos ((zmod2_int_even _).mpr hev)]
      rcases c with ⟨x | x, y | y⟩ <;> simp [shiftTN, shift1, tcN, CellCx.tensor, ising2X, isingZ]
    · have hodd : Odd (Multiplicative.toAdd g) := Int.odd_iff.mpr hm
      rw [if_neg (by omega), if_neg ((zmod2_int_odd _).mpr hodd)]
      rcases c with ⟨x | x, y | y⟩ <;> simp [shiftTN, shift1, tcNGen, tcN, CellCx.tensor, ising2X, isingZ]
  · intro c g
    simp only [tcNAct, actR]
    rcases Int.emod_two_eq_zero_or_one (Multiplicative.toAdd g) with hm | hm
    · have hev : Even (Multiplicative.toAdd g) := Int.even_iff.mpr hm
      have hc0 := emCliff_zpar_even g hev
      rw [if_pos hm]
      have hid : Finsupp.mapRange (emCliff zpar g) (emCliff zpar g).map_zero ((tcN n).stab c) =
          (tcN n).stab c := by
        refine Finsupp.ext fun q => ?_
        simp [hc0]
      simp only [relabel, permute, hid]
      rw [tcN_stab_shiftTN]
      simp only [relabel]
      refine Finsupp.mapDomain_congr fun x _ => ?_
      simp [hm]
    · have hodd : Odd (Multiplicative.toAdd g) := Int.odd_iff.mpr hm
      have hc1 := emCliff_zpar_odd g hodd
      rw [if_neg (by omega)]
      rw [tcN_stab_shiftTN, tcN_stab_tcNGen]
      simp only [hc1, relabel, permute]
      rw [← Finsupp.mapDomain_comp]
      refine Finsupp.mapDomain_congr fun x _ => ?_
      simp [show Multiplicative.toAdd g % 2 ≠ 0 by omega]

private def tc1IsoFun : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) → ℤ × ℤ
  | (.inl e1, .inl v2) => (2 * e1, 2 * v2)
  | (.inr v1, .inl v2) => (2 * v1 - 1, 2 * v2)
  | (.inl e1, .inr k2) => (2 * e1, 2 * k2 + 1)
  | (.inr v1, .inr k2) => (2 * v1 - 1, 2 * k2 + 1)

private def tc1IsoInv : ℤ × ℤ → (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)
  | (x, y) =>
    let p1 := if x % 2 = 0 then Sum.inl (x / 2) else Sum.inr ((x + 1) / 2)
    let p2 := if y % 2 = 0 then Sum.inl (y / 2) else Sum.inr ((y - 1) / 2)
    (p1, p2)

private def tc1IsoEquiv : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) ≃ ℤ × ℤ where
  toFun := tc1IsoFun
  invFun := tc1IsoInv
  left_inv x := by
    rcases x with ⟨a | a, b | b⟩ <;> simp [tc1IsoFun, tc1IsoInv] <;> omega
  right_inv y := by
    rcases y with ⟨x, y⟩
    simp only [tc1IsoInv]
    rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one y with hy | hy <;>
    simp [hx, hy, tc1IsoFun] <;> omega

private lemma horiz_ite (c q : ℤ × ℤ) :
    (if (c.1 + 1, c.2) = q then (1 : ZMod 2) else 0) + (if (c.1 - 1, c.2) = q then 1 else 0) =
      if q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1) then 1 else 0 := by
  by_cases h1 : (c.1 + 1, c.2) = q <;> by_cases h2 : (c.1 - 1, c.2) = q
  · exfalso; simp only [Prod.ext_iff] at h1 h2; omega
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_pos]; simp only [Prod.ext_iff] at h1; exact ⟨h1.2.symm, Or.inl h1.1.symm⟩
  · simp only [h1, h2, ↓reduceIte, zero_add]
    rw [if_pos]; simp only [Prod.ext_iff] at h2; exact ⟨h2.2.symm, Or.inr h2.1.symm⟩
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_neg]; rintro ⟨hy, hx | hx⟩
    · apply h1; ext <;> omega
    · apply h2; ext <;> omega

private lemma vert_ite (c q : ℤ × ℤ) :
    (if (c.1, c.2 + 1) = q then (1 : ZMod 2) else 0) + (if (c.1, c.2 - 1) = q then 1 else 0) =
      if q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1) then 1 else 0 := by
  by_cases h1 : (c.1, c.2 + 1) = q <;> by_cases h2 : (c.1, c.2 - 1) = q
  · exfalso; simp only [Prod.ext_iff] at h1 h2; omega
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_pos]; simp only [Prod.ext_iff] at h1; exact ⟨h1.1.symm, Or.inl h1.2.symm⟩
  · simp only [h1, h2, ↓reduceIte, zero_add]
    rw [if_pos]; simp only [Prod.ext_iff] at h2; exact ⟨h2.1.symm, Or.inr h2.2.symm⟩
  · simp only [h1, h2, ↓reduceIte, add_zero]
    rw [if_neg]; rintro ⟨hx, hy | hy⟩
    · apply h1; ext <;> omega
    · apply h2; ext <;> omega

private lemma nbrs_apply (p q : ℤ × ℤ) :
    nbrs p q =
      (if q.2 = p.2 ∧ (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) then 1 else 0) +
      (if q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1) then 1 else 0) := by
  simp only [nbrs, Finsupp.add_apply, Finsupp.single_apply]
  rw [add_assoc ((if (p.1 + 1, p.2) = q then (1 : ZMod 2) else 0) + _), horiz_ite, vert_ite]

private lemma toric_cob_formula (c q : ℤ × ℤ) :
    toricCode.cob c q =
      (if Even c.1 ∧ q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1) then 1 else 0) +
      (if Even c.2 ∧ q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1) then 1 else 0) := by
  simp only [toricCode]
  rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
  · simp only [h1, h2, and_self, ↓reduceIte, true_and, nbrs_apply]
  · simp only [h1, h2, Int.not_even_iff_odd.mpr h2, Int.not_odd_iff_even.mpr h1,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, add_zero]
    exact horiz_ite c q
  · simp only [h1, h2, Int.not_even_iff_odd.mpr h1, Int.not_odd_iff_even.mpr h2,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, zero_add]
    exact vert_ite c q
  · simp only [Int.not_even_iff_odd.mpr h1, Int.not_even_iff_odd.mpr h2,
      false_and, and_false, ↓reduceIte, Finsupp.zero_apply, add_zero]

private lemma toric_bd_formula (c q : ℤ × ℤ) :
    toricCode.bd c q =
      (if Odd c.1 ∧ q.2 = c.2 ∧ (q.1 = c.1 + 1 ∨ q.1 = c.1 - 1) then 1 else 0) +
      (if Odd c.2 ∧ q.1 = c.1 ∧ (q.2 = c.2 + 1 ∨ q.2 = c.2 - 1) then 1 else 0) := by
  simp only [toricCode]
  rcases Int.even_or_odd c.1 with h1 | h1 <;> rcases Int.even_or_odd c.2 with h2 | h2
  · simp only [Int.not_odd_iff_even.mpr h1, Int.not_odd_iff_even.mpr h2,
      false_and, and_false, ↓reduceIte, Finsupp.zero_apply, add_zero]
  · simp only [h1, h2, Int.not_odd_iff_even.mpr h1, Int.not_even_iff_odd.mpr h2,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, zero_add]
    exact vert_ite c q
  · simp only [h1, h2, Int.not_odd_iff_even.mpr h2, Int.not_even_iff_odd.mpr h1,
      and_self, false_and, and_false, true_and, ↓reduceIte,
      Finsupp.add_apply, Finsupp.single_apply, add_zero]
    exact horiz_ite c q
  · simp only [h1, h2, and_self, ↓reduceIte, true_and, nbrs_apply]

private lemma tc1_iso : CellCx.Iso (tcN 1) toricCode tc1IsoEquiv ∧
    ∀ x, tc1IsoEquiv (tcNGen 1 x) = tc1IsoEquiv x + (1, 1) := by
  have h2m1 : ∀ k : ℤ, Odd (2 * k - 1) := fun k => ⟨k - 1, by ring⟩
  have h2p1 : ∀ k : ℤ, Odd (2 * k + 1) := odd_two_mul_add_one
  constructor
  · intro c
    have hinj := tc1IsoEquiv.injective
    refine ⟨?_, ?_, ?_⟩
    · rcases c with ⟨e1 | v1, v2 | k2⟩
      · simp [tc1IsoEquiv, tc1IsoFun, tcN, CellCx.tensor, ising2X, isingZ, toricCode, even_two_mul]
      · simp [tc1IsoEquiv, tc1IsoFun, tcN, CellCx.tensor, ising2X, isingZ, toricCode, even_two_mul,
          Int.not_even_iff_odd.mpr (h2p1 k2), Int.not_odd_iff_even.mpr (even_two_mul e1)]
      · simp [tc1IsoEquiv, tc1IsoFun, tcN, CellCx.tensor, ising2X, isingZ, toricCode, even_two_mul,
          Int.not_even_iff_odd.mpr (h2m1 v1), Int.not_odd_iff_even.mpr (even_two_mul v2)]
      · simp [tc1IsoEquiv, tc1IsoFun, tcN, CellCx.tensor, ising2X, isingZ, toricCode,
          Int.not_even_iff_odd.mpr (h2m1 v1), Int.not_even_iff_odd.mpr (h2p1 k2), h2m1 v1, h2p1 k2]
    · refine Finsupp.ext fun q => ?_
      rcases tc1IsoEquiv.surjective q with ⟨q0, rfl⟩
      rw [Finsupp.mapDomain_apply hinj, toric_cob_formula]
      rcases c with ⟨e1 | v1, v2 | k2⟩ <;> rcases q0 with ⟨e1' | v1', v2' | k2'⟩ <;>
        simp only [tc1IsoEquiv, tc1IsoFun, Equiv.coe_fn_mk, tcN, CellCx.tensor, ising2X, isingZ,
          mapDomain_prod_fst, mapDomain_prod_snd, Finsupp.add_apply, Finsupp.zero_apply,
          Finsupp.single_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, Nat.cast_one, sub_zero, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          ↓reduceIte, add_zero, zero_add, even_two_mul, h2m1, h2p1,
          Int.not_even_iff_odd.mpr (h2m1 _), Int.not_even_iff_odd.mpr (h2p1 _),
          true_and, false_and, and_true, and_false, Prod.ext_iff]
      all_goals
        first
        | rfl
        | (split_ifs <;> first | (exfalso; omega) | rfl)
        | (by_cases hA : v2 = v2'
           · simp only [hA, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | rfl
           · simp only [hA, ↓reduceIte, show 2 * v2' ≠ 2 * v2 by omega, false_and, true_and]
             split_ifs <;> first | (exfalso; omega) | rfl)
        | (by_cases hA : e1 = e1'
           · simp only [hA, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | rfl
           · simp only [hA, ↓reduceIte, show 2 * e1' ≠ 2 * e1 by omega, false_and, true_and]
             split_ifs <;> first | (exfalso; omega) | rfl)
    · refine Finsupp.ext fun q => ?_
      rcases tc1IsoEquiv.surjective q with ⟨q0, rfl⟩
      rw [Finsupp.mapDomain_apply hinj, toric_bd_formula]
      rcases c with ⟨e1 | v1, v2 | k2⟩ <;> rcases q0 with ⟨e1' | v1', v2' | k2'⟩ <;>
        simp only [tc1IsoEquiv, tc1IsoFun, Equiv.coe_fn_mk, tcN, CellCx.tensor, ising2X, isingZ,
          mapDomain_prod_fst, mapDomain_prod_snd, Finsupp.add_apply, Finsupp.zero_apply,
          Finsupp.single_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, Nat.cast_one, add_zero, zero_add, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
          ↓reduceIte, h2m1, h2p1,
          Int.not_odd_iff_even.mpr (even_two_mul _),
          true_and, false_and, and_true, and_false, Prod.ext_iff]
      all_goals
        first
        | rfl
        | (split_ifs <;> first | (exfalso; omega) | rfl)
        | (by_cases hA : k2 = k2'
           · simp only [hA, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | rfl
           · simp only [hA, ↓reduceIte, show 2 * k2' + 1 ≠ 2 * k2 + 1 by omega, false_and, true_and]
             split_ifs <;> first | (exfalso; omega) | rfl)
        | (by_cases hA : v1 = v1'
           · simp only [hA, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | rfl
           · simp only [hA, ↓reduceIte, show 2 * v1' - 1 ≠ 2 * v1 - 1 by omega, false_and, true_and]
             split_ifs <;> first | (exfalso; omega) | rfl)
  · intro x
    rcases x with ⟨e1 | v1, v2 | k2⟩ <;>
      simp [tc1IsoEquiv, tc1IsoFun, tcNGen, Prod.ext_iff] <;> ring_nf <;> simp

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (tcN n).IsValid ∧
    (∃ act : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) → Multiplicative ℤ → (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ),
      IsEmSymR (tcN n) act zpar ∧ ∀ x, act x (Multiplicative.ofAdd 1) = tcNGen n x) ∧
    (n = 1 → ∃ φ : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) ≃ ℤ × ℤ, CellCx.Iso (tcN 1) toricCode φ ∧
      ∀ x, φ (tcNGen 1 x) = φ x + (1, 1)) := by
  refine ⟨tcN_isValid n, ⟨tcNAct n, tcN_isEmSymR n, fun x => ?_⟩, ?_⟩
  · simp [tcNAct, shiftTN_zero]
  · intro hn1
    subst hn1
    exact ⟨tc1IsoEquiv, tc1_iso⟩
