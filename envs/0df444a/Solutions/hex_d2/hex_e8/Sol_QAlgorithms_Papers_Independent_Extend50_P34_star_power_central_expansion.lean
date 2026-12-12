-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P34.star_power_central_expansion
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T02:36:39.95733+00:00
-- url     : https://prove2.me/submissions/cf62e77b-48f0-4d1b-8330-c14d157c27c1

import Definitions.hex_0f.hex_a7.Def_QAlgorithms_Papers_Independent_Extend50_P34
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NoncommRing
import Theorems.hex_58.hex_2f.Thm_QAlgorithms_Papers_Independent_Extend50_P34_character_convolution_identity

set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open scoped BigOperators
open QAlgorithms QAlgorithms.Schur
open QAlgorithms.Papers.Independent.Extend50.P34
open Equiv.Perm

namespace ShiftedPowerExpansion
attribute [local instance] Classical.propDecidable

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)

open Equiv.Perm in
private def cycleIndex {n : ℕ} (p : G n) (i : Fin n) :
    p.cycleFactorsFinset ⊕ Function.fixedPoints p :=
  if hi : i ∈ p.support then
    Sum.inl ⟨p.cycleOf i, cycleOf_mem_cycleFactorsFinset_iff.mpr hi⟩
  else Sum.inr ⟨i, notMem_support.mp hi⟩

open Equiv.Perm in
private lemma cycleIndex_eq {n : ℕ} (p : G n) (i j : Fin n) :
    cycleIndex p i = cycleIndex p j ↔ p.SameCycle i j := by
  by_cases hi : i ∈ p.support <;> by_cases hj : j ∈ p.support
  · simp only [cycleIndex, dif_pos hi, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact (sameCycle_iff_cycleOf_eq_of_mem_support hi hj).symm
  · simp only [cycleIndex, dif_pos hi, dif_neg hj, reduceCtorEq, false_iff]
    exact fun h => hj (h.mem_support_iff.mp hi)
  · simp only [cycleIndex, dif_pos hj, dif_neg hi, reduceCtorEq, false_iff]
    exact fun h => hi (h.mem_support_iff.mpr hj)
  · simp only [cycleIndex, dif_neg hi, dif_neg hj, Sum.inr.injEq, Subtype.mk.injEq]
    exact ⟨fun h => h.sameCycle p, fun h => h.eq_of_left (notMem_support.mp hi)⟩

private noncomputable def cycleRepresentative {n : ℕ} (p : G n) :
    (p.cycleFactorsFinset ⊕ Function.fixedPoints p) → Fin n := by
  intro c
  rcases c with (⟨w, hw⟩ | ⟨i, _⟩)
  · exact ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose
  · exact i

private lemma cycleRepresentative_spec {n : ℕ} (p : G n)
    (c : p.cycleFactorsFinset ⊕ Function.fixedPoints p) : cycleIndex p (cycleRepresentative p c) = c := by
  rcases c with (⟨w, hw⟩ | ⟨i, hi⟩)
  · let j := cycleRepresentative p (Sum.inl ⟨w, hw⟩)
    have hm : w j ≠ j := ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hw).1).choose_spec.1
    have h := Equiv.Perm.cycle_is_cycleOf (Equiv.Perm.mem_support.mpr hm) hw
    have hj : j ∈ p.support := Equiv.Perm.support_cycleOf_le p j (h ▸ Equiv.Perm.mem_support.mpr hm)
    change cycleIndex p j = Sum.inl ⟨w, hw⟩
    simp only [cycleIndex, dif_pos hj, Sum.inl.injEq, Subtype.mk.injEq]
    exact h.symm
  · have hn : i ∉ p.support := Equiv.Perm.notMem_support.mpr hi
    simp [cycleRepresentative, cycleIndex, hn]

private def wordEquiv {d n : ℕ} (p : G n) :
    {x : Fin n → Fin d // x ∘ p = x} ≃
      (p.cycleFactorsFinset ⊕ Function.fixedPoints p → Fin d) := by
  have hconst (x : {x : Fin n → Fin d // x ∘ p = x}) (i j : Fin n)
      (h : p.SameCycle i j) : x.val i = x.val j := by
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_pow_eq p h
    have he (k : ℕ) : x.val ((p ^ k) i) = x.val i := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrFun x.property ((p ^ k) i)).trans ih
    rw [← hm.2.2, he m]
  refine ⟨fun x c => x.val (cycleRepresentative p c), fun f => ⟨fun i => f (cycleIndex p i), ?_⟩, ?_, ?_⟩
  · funext i
    exact congrArg f ((cycleIndex_eq p _ _).mpr ((Equiv.Perm.SameCycle.refl p i).apply_left))
  · intro x
    apply Subtype.ext
    funext i
    exact hconst x _ _ ((cycleIndex_eq p _ _).mp (cycleRepresentative_spec p (cycleIndex p i)))
  · intro f
    funext c
    exact congrArg f (cycleRepresentative_spec p c)

private lemma starPower_sum_cells (k : ℕ) (L : YoungDiagram) :
    starPower k L = ∑ c ∈ L.cells, (((content c : ℝ) + 1/2)^k - ((content c : ℝ) - 1/2)^k) := by
  classical
  let f (c : ℕ × ℕ) : ℝ := (((content c : ℝ) + 1/2)^k - ((content c : ℝ) - 1/2)^k)
  change _ = ∑ c ∈ L.cells, f c
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.range (L.colLen 0))]
  · unfold starPower starShift
    apply Finset.sum_congr rfl
    intro i _
    change _ = ∑ c ∈ L.row i, f c
    rw [YoungDiagram.row_eq_prod, Finset.sum_product, Finset.sum_singleton]
    have ht (m : ℕ) : (∑ j ∈ Finset.range m, f (i,j)) =
        ((m : ℝ) - i - 1/2)^k - (-(i : ℝ) - 1/2)^k := by
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp only [f, content, Prod.fst, Prod.snd]
          push_cast
          ring_nf
    rw [ht]
    congr 1 <;> congr 1 <;> ring
  · intro c hc
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (L.up_left_mem le_rfl (Nat.zero_le _) hc))

private abbrev FixedWords {n : ℕ} (d : ℕ) (p : G n) :=
  {x : Fin n → Fin d // x ∘ p = x}

private lemma card_fixed_words {n d : ℕ} (p : G n) :
    Fintype.card (FixedWords d p) = d^(fullCycle p).card := by
  rw [Fintype.card_congr (wordEquiv p), Fintype.card_fun, Fintype.card_fin]
  have hf : Fintype.card (Function.fixedPoints p) = n - p.support.card := by
    rw [Equiv.Perm.card_fixedPoints, Fintype.card_fin, Equiv.Perm.sum_cycleType]
  simp only [Fintype.card_sum, Fintype.card_coe, hf, fullCycle, Equiv.Perm.cycleType_def,
    Multiset.card_add, Multiset.card_map, Finset.card_def, Multiset.card_replicate]

/-- Padding a fixed word extends it across the new point in the zero-cycle insertion. -/
private def fixedWords_newCycle {n d : ℕ} (p : G n) :
    FixedWords d (decomposeFin.symm (0,p)) ≃ Fin d × FixedWords d p := by
  let forward (x : FixedWords d (decomposeFin.symm (0,p))) : Fin d × FixedWords d p :=
    ⟨x.val 0, ⟨fun i => x.val i.succ, by
      funext i
      have h := congrFun x.property i.succ
      simpa using h⟩⟩
  let back (x : Fin d × FixedWords d p) : FixedWords d (decomposeFin.symm (0,p)) :=
    ⟨Fin.cases x.1 x.2.val, by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using congrFun x.2.property j⟩
  refine ⟨forward, back, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  · intro x
    rfl

private def fixedWords_insert {n d : ℕ} (p : G n) (z : Fin n) :
    FixedWords d (decomposeFin.symm (z.succ,p)) ≃ FixedWords d p := by
  let q := decomposeFin.symm (z.succ,p)
  have hzero : q 0 = z.succ := by simp [q]
  have hsucc (j : Fin n) : q j.succ = Equiv.swap 0 z.succ (p j).succ := by simp [q]
  let forward (x : FixedWords d q) : FixedWords d p :=
    ⟨fun i => x.val i.succ, by
      funext i
      change x.val (p i).succ = x.val i.succ
      have hx0 : x.val z.succ = x.val 0 := by
        simpa only [Function.comp_apply, hzero] using congrFun x.property 0
      have hx := congrFun x.property i.succ
      simp only [Function.comp_apply, hsucc] at hx
      by_cases h : p i = z
      · simpa [h, hx0] using hx
      · simpa [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun he => h (Fin.succ_injective _ he))] using hx⟩
  let back (x : FixedWords d p) : FixedWords d q :=
    ⟨Fin.cases (x.val z) x.val, by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (Fin.cases (motive := fun _ => Fin d) (x.val z) x.val (q 0)) = x.val z
        rw [hzero]
        rfl
      · change (Fin.cases (motive := fun _ => Fin d) (x.val z) x.val (q j.succ)) = x.val j
        rw [hsucc]
        have hx := congrFun x.property j
        by_cases h : p j = z
        · simpa [h] using hx
        · simpa [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun he => h (Fin.succ_injective _ he))] using hx⟩
  refine ⟨forward, back, ?_, fun _ => rfl⟩
  intro x
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  have hx : x.val (q 0) = x.val 0 := congrFun x.property 0
  rw [hzero] at hx
  exact hx

private lemma insertion_fullCycle_card {n : ℕ} (v : Fin (n+1)) (p : G n) :
    (fullCycle (decomposeFin.symm (v,p))).card =
      (fullCycle p).card + if v = 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) v
  · have hx := Fintype.card_congr (fixedWords_newCycle (n := n) (d := 2) p)
    rw [Fintype.card_prod, Fintype.card_fin, card_fixed_words, card_fixed_words, ← pow_succ'] at hx
    exact (pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide)) hx
  · have hx := Fintype.card_congr (fixedWords_insert (n := n) (d := 2) p i)
    rw [card_fixed_words, card_fixed_words] at hx
    simpa only [Fin.succ_ne_zero, if_false, Nat.add_zero] using
      (pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide)) hx

private lemma succ_zero_notin (n : ℕ) : (0 : Fin (n+1)) ∉ Set.range (Fin.succEmb n) := by
  rintro ⟨x,h⟩
  exact Fin.succ_ne_zero x h

private def extendSucc (n : ℕ) : G n →* G (n+1) where
  toFun p := p.viaFintypeEmbedding (Fin.succEmb n)
  map_one' := by
    apply Equiv.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (succ_zero_notin n)
    · simpa only [one_apply, Fin.coe_succEmb] using (Equiv.Perm.viaFintypeEmbedding_apply_image (1 : G n) (Fin.succEmb n) j)
  map_mul' p q := by
    apply Equiv.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h (a : G n) : a.viaFintypeEmbedding (Fin.succEmb n) 0 = 0 :=
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (succ_zero_notin n)
      change _ = p.viaFintypeEmbedding (Fin.succEmb n) (q.viaFintypeEmbedding (Fin.succEmb n) 0)
      rw [h q, h p, h (p*q)]
    · change _ = p.viaFintypeEmbedding (Fin.succEmb n)
        (q.viaFintypeEmbedding (Fin.succEmb n) ((Fin.succEmb n) j))
      rw [Equiv.Perm.viaFintypeEmbedding_apply_image, Equiv.Perm.viaFintypeEmbedding_apply_image]
      exact Equiv.Perm.viaFintypeEmbedding_apply_image _ _ j

private lemma decompose_as_swap {n : ℕ} (v : Fin (n+1)) (p : G n) :
    decomposeFin.symm (v,p) = Equiv.swap 0 v * extendSucc n p := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h : extendSucc n p 0 = 0 :=
      Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (succ_zero_notin n)
    simp [h, Equiv.Perm.mul_apply]
  · have h : extendSucc n p j.succ = (p j).succ :=
      Equiv.Perm.viaFintypeEmbedding_apply_image _ _ j
    simp [h, Equiv.Perm.mul_apply]

open Polynomial in
private def cyclePolynomial (n : ℕ) : Polynomial (MonoidAlgebra ℚ (G n)) :=
  ∑ p : G n, monomial (fullCycle p).card (MonoidAlgebra.of ℚ (G n) p)

private def firstJucys (n : ℕ) : MonoidAlgebra ℚ (G (n+1)) :=
  ∑ j : Fin n, MonoidAlgebra.of ℚ (G (n+1)) (Equiv.swap 0 j.succ)

open Polynomial in
private lemma cyclePolynomial_succ (n : ℕ) :
    cyclePolynomial (n+1) = (X + C (firstJucys n)) *
      (cyclePolynomial n).map (MonoidAlgebra.mapDomainRingHom ℚ (extendSucc n)) := by
  classical
  unfold cyclePolynomial
  rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type, Polynomial.map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Fin.sum_univ_succ]
  simp only [insertion_fullCycle_card, if_true, Fin.succ_ne_zero, if_false, Nat.add_zero]
  simp only [decompose_as_swap, Equiv.swap_self, Equiv.Perm.refl_mul]
  rw [add_mul]
  have hmap : (monomial (fullCycle p).card (MonoidAlgebra.of ℚ (G n) p)).map
      (MonoidAlgebra.mapDomainRingHom ℚ (extendSucc n)) =
      monomial (fullCycle p).card (MonoidAlgebra.of ℚ (G (n+1)) (extendSucc n p)) := by
    simp [MonoidAlgebra.of]
  rw [hmap]
  congr 1
  · rw [show (X : Polynomial (MonoidAlgebra ℚ (G (n+1)))) = monomial 1 1 by rfl,
      monomial_mul_monomial, one_mul]
    simp only [Nat.add_comm ((fullCycle p).card) 1]
  · unfold firstJucys
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [show C ((MonoidAlgebra.of ℚ (G (n+1))) (Equiv.swap 0 j.succ)) = monomial 0
      ((MonoidAlgebra.of ℚ (G (n+1))) (Equiv.swap 0 j.succ)) by rfl,
      monomial_mul_monomial, zero_add, ← map_mul]

private lemma fullCycle_sum {n : ℕ} (p : G n) : (fullCycle p).sum = n := by
  have hs : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
  simp [fullCycle, Equiv.Perm.sum_cycleType, hs]

private lemma fullCycle_pos {n : ℕ} (p : G n) : ∀ x ∈ fullCycle p, 0 < x := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hx | hx
  · exact (Equiv.Perm.two_le_of_mem_cycleType hx).trans_lt' (by decide)
  · obtain rfl := Multiset.eq_of_mem_replicate hx
    decide

private def diagramOfCycles {n : ℕ} (p : G n) : YoungDiagram :=
  YoungDiagram.ofRowLens ((fullCycle p).sort (· ≥ ·))
    (Multiset.pairwise_sort _ _).sortedGE

private lemma diagramOfCycles_rows {n : ℕ} (p : G n) :
    ((diagramOfCycles p).rowLens : Multiset ℕ) = fullCycle p := by
  unfold diagramOfCycles
  rw [YoungDiagram.rowLens_ofRowLens_eq_self]
  · exact Multiset.sort_eq _ _
  · intro x hx
    exact fullCycle_pos p x (by simpa using (show x ∈ (((fullCycle p).sort (· ≥ ·)) : Multiset ℕ) from hx))

private lemma diagramOfCycles_length {n : ℕ} (p : G n) :
    (diagramOfCycles p).colLen 0 = (fullCycle p).card := by
  have h := congrArg Multiset.card (diagramOfCycles_rows p)
  simpa using h

end ShiftedPowerExpansion

noncomputable section
open scoped BigOperators
open QAlgorithms.Papers.Independent.Extend50.P34

namespace ShiftedPowerExpansion
open Polynomial


private def shiftedCharacterPolynomial (L : YoungDiagram) (u : G L.card) : Polynomial ℝ :=
  ∑ w : G L.card, monomial (fullCycle (u*w)).card (character L w)

private def contentsPolynomial (L : YoungDiagram) : Polynomial ℝ :=
  ∏ c ∈ L.cells, (X + C (content c : ℝ))

private lemma content_scalar_polynomial (L : YoungDiagram) (u : G L.card) :
    shiftedCharacterPolynomial L u = C (character L u) * contentsPolynomial L := by
  apply Polynomial.eq_of_infinite_eval_eq
  let g (n : ℕ) : ℝ := (n : ℝ) + 1
  have hinj : Function.Injective g := by
    intro a b h
    exact_mod_cast add_right_cancel h
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro x ⟨n, rfl⟩
  have h := character_convolution_identity L u (n+1) (Nat.succ_pos _)
  have hne : (L.card.factorial : ℝ) ≠ 0 := by positivity
  have he : (∑ w : G L.card, character L w * ((n+1 : ℕ) : ℝ)^(fullCycle (u*w)).card) =
      character L u * contentProduct ((n+1 : ℕ) : ℝ) L := (div_left_inj' hne).mp h
  simpa [shiftedCharacterPolynomial, contentsPolynomial, contentProduct, g,
    Polynomial.eval_finsetSum, Polynomial.eval_prod] using he

private lemma content_scalar_coeff (L : YoungDiagram) (u : G L.card) (t : ℕ) :
    (∑ w : G L.card, if (fullCycle (u*w)).card = t then character L w else 0) =
      character L u * (contentsPolynomial L).coeff t := by
  have h := congrArg (fun P : Polynomial ℝ => P.coeff t) (content_scalar_polynomial L u)
  simpa only [shiftedCharacterPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_C_mul] using h

end ShiftedPowerExpansion

noncomputable section
open scoped BigOperators

namespace LogDerivative

variable {R : Type*} [Ring R]

private def mulPowers (B : R) : PowerSeries R := PowerSeries.mk (fun k => (-B)^k)

private lemma one_add_mulPowers_mul (B : R) :
    (1 + PowerSeries.C B * PowerSeries.X) * mulPowers B = 1 := by
  ext k
  cases k with
  | zero => simp [mulPowers, add_mul]
  | succ k =>
      rw [add_mul, one_mul, mul_assoc]
      simp only [map_add, PowerSeries.coeff_mk, mulPowers]
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp [PowerSeries.coeff_mk, pow_succ']

end LogDerivative

noncomputable section

namespace MarkedStarWords
open Polynomial

variable {R : Type*} [Ring R]

open PowerSeries in
private def formalDerivative (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun k => (k+1 : ℕ) • PowerSeries.coeff (k+1) f

open PowerSeries in
private lemma derivative_linear_mul (B : R) (f : PowerSeries R) :
    formalDerivative ((1 + PowerSeries.C B * PowerSeries.X) * f) =
      PowerSeries.C B * f + (1 + PowerSeries.C B * PowerSeries.X) * formalDerivative f := by
  ext k
  have h (g : PowerSeries R) : PowerSeries.C B * PowerSeries.X * g = PowerSeries.C B * (PowerSeries.X * g) :=
    mul_assoc _ _ _
  simp only [formalDerivative, PowerSeries.coeff_mk, add_mul, one_mul, h, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, nsmul_eq_mul']
  cases k with
  | zero => simp [add_comm]
  | succ k =>
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    push_cast
    noncomm_ring

end MarkedStarWords
namespace ShiftedPowerExpansion

open PowerSeries

section Series
variable {R : Type*} [Ring R]

private def linearFactor (a : R) : PowerSeries R := 1 + C a * X

private def logLinear (a : R) : PowerSeries R :=
  PowerSeries.mk fun k => (-a)^k * a

private lemma logLinear_eq_geometric (a : R) :
    logLinear a = LogDerivative.mulPowers a * C a := by
  ext k
  rw [logLinear, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C,
    LogDerivative.mulPowers, PowerSeries.coeff_mk]

private lemma linearFactor_mul_logLinear (a : R) : linearFactor a * logLinear a = C a := by
  rw [logLinear_eq_geometric, ← mul_assoc]
  exact congrArg (· * C a) (LogDerivative.one_add_mulPowers_mul a) |>.trans (one_mul _)

private lemma derivative_factor_of_commute (a : R) (p q : PowerSeries R)
    (hc : Commute (C a) p) (hp : MarkedStarWords.formalDerivative p = p * q) :
    MarkedStarWords.formalDerivative (linearFactor a * p) =
      (linearFactor a * p) * (logLinear a + q) := by
  have hf : Commute (linearFactor a) p :=
    (Commute.one_left p).add_left (hc.mul_left (PowerSeries.commute_X p).symm)
  rw [show MarkedStarWords.formalDerivative (linearFactor a * p) =
    C a * p + linearFactor a * MarkedStarWords.formalDerivative p from
    MarkedStarWords.derivative_linear_mul a p, hp, mul_add, ← mul_assoc (linearFactor a) p q]
  congr 1
  rw [hf.eq, mul_assoc, linearFactor_mul_logLinear, hc.eq]

private lemma commute_C_of_coeff (a : R) (p : PowerSeries R)
    (hc : ∀ k, Commute a (PowerSeries.coeff k p)) : Commute (C a) p := by
  show C a * p = p * C a
  ext k
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C]
  exact (hc k).eq

private lemma derivative_map {S : Type*} [Ring S] (f : R →+* S) (p : PowerSeries R) :
    MarkedStarWords.formalDerivative (p.map f) = (MarkedStarWords.formalDerivative p).map f := by
  ext k
  simp only [MarkedStarWords.formalDerivative, PowerSeries.coeff_mk, PowerSeries.coeff_map,
    map_nsmul]

end Series
end ShiftedPowerExpansion

namespace ShiftedPowerExpansion

open PowerSeries Equiv.Perm
attribute [local instance] Classical.propDecidable

private abbrev A (n : ℕ) := MonoidAlgebra ℚ (G n)

private abbrev basis (n : ℕ) : G n →* A n := MonoidAlgebra.of ℚ (G n)

private abbrev extendA (n : ℕ) : A n →+* A (n+1) :=
  MonoidAlgebra.mapDomainRingHom ℚ (extendSucc n)

private def reciprocalCycles (n : ℕ) : PowerSeries (A n) :=
  ((cyclePolynomial n).reflect n : Polynomial (A n))

private lemma fullCycle_card_le {n : ℕ} (p : G n) : (fullCycle p).card ≤ n := by
  have aux (m : Multiset ℕ) (h : ∀ x ∈ m, 0 < x) : m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a as ih =>
      have ha := h a (Multiset.mem_cons_self _ _)
      have hle := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.card_cons, Multiset.sum_cons]
      omega
  exact (aux (fullCycle p) (fullCycle_pos p)).trans_eq (fullCycle_sum p)

private lemma cyclePolynomial_degree_le (n : ℕ) : (cyclePolynomial n).natDegree ≤ n := by
  unfold cyclePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro p _
  exact (Polynomial.natDegree_monomial_le _).trans (fullCycle_card_le p)

private lemma reciprocalCycles_coeff (n k : ℕ) :
    PowerSeries.coeff k (reciprocalCycles n) =
      ∑ p : G n, if n - (fullCycle p).card = k then basis n p else 0 := by
  rw [reciprocalCycles, Polynomial.coeff_coe, Polynomial.coeff_reflect, cyclePolynomial,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.coeff_monomial]
  have hc := fullCycle_card_le p
  have he : (fullCycle p).card = Polynomial.revAt n k ↔ n - (fullCycle p).card = k := by
    by_cases hk : k ≤ n
    · rw [Polynomial.revAt_le hk]
      omega
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : n < k)]
      omega
  simp only [he]

private lemma reciprocalCycles_zero : reciprocalCycles 0 = 1 := by
  ext k
  cases k with
  | zero => simp [reciprocalCycles_coeff, ← MonoidAlgebra.one_def]
  | succ k => simp [reciprocalCycles_coeff, PowerSeries.coeff_one]

private lemma powerSeries_map_polynomial {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (p : Polynomial R) :
    ((p.map f : Polynomial S) : PowerSeries S) = (p : PowerSeries R).map f := by
  ext k
  simp [Polynomial.coeff_map]

private lemma reciprocalCycles_succ (n : ℕ) :
    reciprocalCycles (n+1) = linearFactor (firstJucys n) * (reciprocalCycles n).map (extendA n) := by
  unfold reciprocalCycles
  rw [cyclePolynomial_succ]
  have h := Polynomial.reflect_mul (F := 1) (G := n) (Polynomial.X + Polynomial.C (firstJucys n))
    ((cyclePolynomial n).map (extendA n)) (Polynomial.natDegree_X_add_C _).le
    ((Polynomial.natDegree_map_le).trans (cyclePolynomial_degree_le n))
  rw [Nat.add_comm 1 n] at h
  rw [h, Polynomial.reflect_map, Polynomial.coe_mul, Polynomial.reflect_add, Polynomial.reflect_one_X,
    Polynomial.reflect_C, pow_one, Polynomial.coe_add, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, powerSeries_map_polynomial]
  rfl

private lemma firstJucys_commute_basis (n : ℕ) (p : G n) :
    Commute (firstJucys n) (basis (n+1) (extendSucc n p)) := by
  show _ * _ = _ * _
  unfold firstJucys
  rw [Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp p]
  apply Finset.sum_congr rfl
  intro j _
  simp only [← map_mul]
  congr 1
  have hz : extendSucc n p 0 = 0 :=
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (succ_zero_notin n)
  have hj : extendSucc n p j.succ = (p j).succ :=
    Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _
  exact ((Equiv.mul_swap_eq_swap_mul (extendSucc n p) 0 j.succ).trans
    (by rw [hz, hj])).symm

private lemma firstJucys_commute_reciprocalCycles (n : ℕ) :
    Commute (C (firstJucys n)) ((reciprocalCycles n).map (extendA n)) := by
  apply commute_C_of_coeff
  intro k
  rw [PowerSeries.coeff_map, reciprocalCycles_coeff, map_sum]
  apply Commute.sum_right
  intro i _
  split_ifs
  · simpa [extendA, basis, MonoidAlgebra.of] using firstJucys_commute_basis n i
  · simp

private def jucysLog : (n : ℕ) → PowerSeries (A n)
  | 0 => 0
  | n+1 => logLinear (firstJucys n) + (jucysLog n).map (extendA n)

private lemma reciprocalCycles_derivative (n : ℕ) :
    MarkedStarWords.formalDerivative (reciprocalCycles n) = reciprocalCycles n * jucysLog n := by
  induction n with
  | zero =>
    rw [reciprocalCycles_zero, jucysLog, mul_zero]
    ext k
    simp [MarkedStarWords.formalDerivative, PowerSeries.coeff_one]
  | succ n ih =>
    rw [reciprocalCycles_succ, jucysLog]
    apply derivative_factor_of_commute _ _ _ (firstJucys_commute_reciprocalCycles n)
    rw [derivative_map, ih, map_mul]

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open PowerSeries
open scoped Matrix
attribute [local instance] Classical.propDecidable

private lemma reflected_contents_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (((∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))).reflect s.card : Polynomial ℝ) : PowerSeries ℝ) =
      ∏ i ∈ s, linearFactor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd : (∏ i ∈ s, (Polynomial.X + Polynomial.C (f i))).natDegree ≤ s.card := by
      exact (Polynomial.natDegree_prod_le _ _).trans (by simp [Polynomial.natDegree_X_add_C])
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm,
      Polynomial.reflect_mul _ _ (Polynomial.natDegree_X_add_C _).le hd, Polynomial.coe_mul,
      Polynomial.reflect_add, Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one,
      Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, ih]
    rfl

private def contentSeries (L : YoungDiagram) : PowerSeries ℝ :=
  ∏ c ∈ L.cells, linearFactor (content c : ℝ)

private lemma contentSeries_reflect (L : YoungDiagram) :
    ((contentsPolynomial L).reflect L.card : PowerSeries ℝ) = contentSeries L :=
  reflected_contents_prod L.cells (fun c => content c)

private lemma contentSeries_derivative (L : YoungDiagram) :
    MarkedStarWords.formalDerivative (contentSeries L) = contentSeries L *
      ∑ c ∈ L.cells, logLinear (content c : ℝ) := by
  unfold contentSeries
  generalize L.cells = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
    ext k
    simp [MarkedStarWords.formalDerivative, PowerSeries.coeff_one]
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact derivative_factor_of_commute _ _ _ (Commute.all _ _) ih

private lemma contentSeries_coeff_zero (L : YoungDiagram) : PowerSeries.coeff 0 (contentSeries L) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [contentSeries, linearFactor]

private lemma projection_adjoint {d n : ℕ} (Y : Partition d n) :
    (spechtProjection Y)ᴴ = spechtProjection Y := by
  apply Matrix.ext
  intro i j
  let K := spechtSpace Y
  change star (inner ℂ (ket j) (K.starProjection (ket i))) =
    inner ℂ (ket i) (K.starProjection (ket j))
  exact (inner_conj_symm (𝕜 := ℂ) (K.starProjection (ket i)) (ket j)).trans
    (K.inner_starProjection_left_eq_right (ket i) (ket j))

private lemma regular_adjoint {n : ℕ} (p : G n) : (leftRegular p)ᴴ = leftRegular p⁻¹ := by
  apply Matrix.ext
  intro i j
  have he : j = p * i ↔ i = p⁻¹ * j := by
    constructor <;> intro h <;> rw [h] <;> group
  rw [Matrix.conjTranspose_apply]
  simp only [leftRegular, Matrix.of_apply, he]
  split_ifs <;> simp

private lemma character_inv (L : YoungDiagram) (p : G L.card) :
    character L p⁻¹ = character L p := by
  have h : star (spechtCharacter (ownShape L) p) = spechtCharacter (ownShape L) p⁻¹ := by
    unfold spechtCharacter
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, projection_adjoint,
      regular_adjoint, Matrix.trace_mul_comm]
  have he := congrArg Complex.re h
  exact he.symm

private lemma fullCycle_inv {n : ℕ} (p : G n) : fullCycle p⁻¹ = fullCycle p := by
  simp [fullCycle, Equiv.Perm.cycleType_inv, Equiv.Perm.support_inv]

private def evaluateCharacter (L : YoungDiagram) : A L.card →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ (character L) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

private lemma evaluateCharacter_basis (L : YoungDiagram) (p : G L.card) :
    evaluateCharacter L (basis L.card p) = character L p := by
  simp [evaluateCharacter, basis, MonoidAlgebra.of, Finsupp.linearCombination_single]

private lemma evaluateCharacter_cycleBasis (L : YoungDiagram) (q : G L.card) (k : ℕ) :
    evaluateCharacter L (PowerSeries.coeff k (reciprocalCycles L.card) * basis L.card q) =
      PowerSeries.coeff k (contentSeries L) * character L q := by
  let n := L.card
  rw [reciprocalCycles_coeff, Finset.sum_mul, map_sum, ← contentSeries_reflect, Polynomial.coeff_coe,
    Polynomial.coeff_reflect]
  have hh (p : G n) : evaluateCharacter L
      ((if n - (fullCycle p).card = k then basis n p else 0) * basis n q) =
      if n - (fullCycle p).card = k then character L (p*q) else 0 := by
    split_ifs
    · rw [← map_mul, evaluateCharacter_basis]
    · rw [zero_mul, map_zero]
  change (∑ p : G n, evaluateCharacter L ((if n - (fullCycle p).card = k then
    basis n p else 0) * basis n q)) = _
  simp_rw [hh]
  have he (p : G n) : (fullCycle (q * (p*q)⁻¹)).card = (fullCycle p).card := by
    have hp : q * (p*q)⁻¹ = p⁻¹ := by group
    rw [hp, fullCycle_inv]
  have hc (p : G n) : n - (fullCycle p).card = k ↔ (fullCycle p).card = Polynomial.revAt n k := by
    have hn := fullCycle_card_le p
    by_cases hk : k ≤ n
    · rw [Polynomial.revAt_le hk]
      omega
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : n < k)]
      omega
  let e : G n ≃ G n := (Equiv.mulRight q).trans (Equiv.inv (G n))
  have hterm (p : G n) : (if n - (fullCycle p).card = k then character L (p*q) else 0) =
      if (fullCycle (q * e p)).card = Polynomial.revAt n k then character L (e p) else 0 := by
    change _ = if (fullCycle (q * (p*q)⁻¹)).card = Polynomial.revAt n k then character L (p*q)⁻¹ else 0
    simp only [he, character_inv, hc]
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun w : G n => if (fullCycle (q*w)).card = Polynomial.revAt n k then character L w else 0),
    content_scalar_coeff, mul_comm]

private lemma evaluateCharacter_cycleMul (L : YoungDiagram) (k : ℕ) (z : A L.card) :
    evaluateCharacter L (PowerSeries.coeff k (reciprocalCycles L.card) * z) =
      PowerSeries.coeff k (contentSeries L) * evaluateCharacter L z := by
  induction z using MonoidAlgebra.induction_on with
  | of q =>
    rw [evaluateCharacter_cycleBasis, evaluateCharacter_basis]
  | add a b ha hb => simp [mul_add, ha, hb]
  | smul r a ha =>
    rw [mul_smul_comm, map_smul, map_smul, ha, Rat.smul_def, Rat.smul_def]
    ring

private lemma evaluateCharacter_jucysLog (L : YoungDiagram) (k : ℕ) :
    evaluateCharacter L (PowerSeries.coeff k (jucysLog L.card)) =
       PowerSeries.coeff k (∑ c ∈ L.cells, logLinear (content c : ℝ)) * character L 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let q : PowerSeries ℝ := ∑ c ∈ L.cells, logLinear (content c : ℝ)
    let P := contentSeries L
    let r := PowerSeries.coeff (k+1) P
    have hg := congrArg (fun f => evaluateCharacter L (PowerSeries.coeff k f)) (reciprocalCycles_derivative L.card)
    have hs := congrArg (PowerSeries.coeff k) (contentSeries_derivative L)
    change PowerSeries.coeff k (MarkedStarWords.formalDerivative P) = PowerSeries.coeff k (P*q) at hs
    simp only [MarkedStarWords.formalDerivative, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_nsmul,
      map_sum, evaluateCharacter_cycleMul] at hg hs
    have hspan : evaluateCharacter L (PowerSeries.coeff (k+1) (reciprocalCycles L.card)) =
        r * character L 1 := by
      have h := evaluateCharacter_cycleBasis L 1 (k+1)
      simpa only [map_one, mul_one] using h
    change (k+1) • _ = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      PowerSeries.coeff x.1 P * evaluateCharacter L (PowerSeries.coeff x.2 (jucysLog L.card)) at hg
    have hn : (k+1) • (r * character L 1) = ((k+1) • r) * character L 1 := by
      simp only [nsmul_eq_mul, mul_assoc]
    rw [hspan, hn, show (k+1) • r = (k+1) • PowerSeries.coeff (k+1) P by rfl, hs, Finset.sum_mul] at hg
    have hsum : ∀ i ∈ Finset.HasAntidiagonal.antidiagonal k, i ≠ (0,k) →
        PowerSeries.coeff i.1 P * PowerSeries.coeff i.2 q * character L 1 =
          PowerSeries.coeff i.1 P * evaluateCharacter L (PowerSeries.coeff i.2 (jucysLog L.card)) := by
      rintro ⟨i,j⟩ hi hne
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      have hj : j < k := by
        by_contra! he
        obtain rfl : i = 0 := by omega
        obtain rfl : j = k := by omega
        exact hne rfl
      rw [ih j hj, mul_assoc]
    have h0 : (0,k) ∈ Finset.HasAntidiagonal.antidiagonal k := by simp
    have hrest := Finset.sum_congr rfl (fun i hi => hsum i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1)
    rw [← Finset.sum_erase_add _ _ h0, ← Finset.sum_erase_add _ _ h0] at hg
    rw [hrest, add_right_inj] at hg
    simpa [P, q, contentSeries_coeff_zero] using hg.symm

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm
attribute [local instance] Classical.propDecidable

private abbrev EqualWords {n : ℕ} (p : G n) (a b : Fin n) :=
  {x : FixedWords 2 p // x.val a = x.val b}

private lemma fixedWord_values {n d : ℕ} (p : G n) (x : FixedWords d p) (a : Fin n) :
    wordEquiv p x (cycleIndex p a) = x.val a := by
  exact congrArg (fun w : FixedWords d p => w.val a) ((wordEquiv p).symm_apply_apply x)

private def swapEqualWords {n : ℕ} (p : G n) (a b : Fin n) :
    EqualWords p a b ≃ EqualWords (p * swap a b) a b := by
  have h (x : Fin n → Fin 2) (hx : x a = x b) : x ∘ (p * swap a b) = x ↔ x ∘ p = x := by
    have hswap : x ∘ swap a b = x := by
      funext i
      by_cases hi : i = a
      · simp [hi, hx]
      · by_cases hj : i = b
        · simp [hj, hx]
        · simp [swap_apply_of_ne_of_ne hi hj]
    have hcomp : x ∘ (p * swap a b) = (x ∘ p) ∘ swap a b := rfl
    constructor
    · intro hq
      have h := congrArg (fun f : Fin n → Fin 2 => f ∘ swap a b) (hcomp.symm.trans hq)
      change ((x ∘ p) ∘ ⇑(swap a b)) ∘ ⇑(swap a b) = _ at h
      have he : (⇑(swap a b) : Fin n → Fin n) ∘ swap a b = id := by
        funext i
        exact congrArg (fun g : Equiv.Perm (Fin n) => g i) (Equiv.swap_swap a b)
      simpa only [Function.comp_assoc, he, Function.comp_id, hswap] using h
    · intro hp
      rw [hcomp, hp, hswap]
  exact
    ⟨fun x => ⟨⟨x.val.val, (h _ x.prop).mpr x.val.prop⟩, x.prop⟩,
      fun x => ⟨⟨x.val.val, (h _ x.prop).mp x.val.prop⟩, x.prop⟩, fun _ => rfl, fun _ => rfl⟩

private lemma equalWords_card_same {n : ℕ} (p : G n) (a b : Fin n) (h : p.SameCycle a b) :
    Fintype.card (EqualWords p a b) = 2^(fullCycle p).card := by
  rw [← card_fixed_words (d := 2) p]
  apply Fintype.card_congr
  apply Equiv.subtypeUnivEquiv
  intro x
  rw [← fixedWord_values p x a, ← fixedWord_values p x b, (cycleIndex_eq p a b).mpr h]

private def twoColorsEquiv {β : Type*} [DecidableEq β] (u v : β) (hne : u ≠ v) :
    (β → Fin 2) ≃ Fin 2 × {f : β → Fin 2 // f u = f v} := by
  refine
    ⟨fun f => ⟨f v, ⟨Function.update f v (f u), ?_⟩⟩,
      fun q => Function.update q.2.val v q.1, ?_, ?_⟩
  · simp [hne]
  · intro f
    funext w
    by_cases hw : w = v <;> simp [hw]
  · rintro ⟨a, ⟨f,hf⟩⟩
    apply Prod.ext (by simp)
    apply Subtype.ext
    funext w
    by_cases hw : w = v
    · simp [hw, hne, hf]
    · simp [hw]

private lemma equalWords_card_distinct {n : ℕ} (p : G n) (a b : Fin n) (h : ¬ p.SameCycle a b) :
    2 * Fintype.card (EqualWords p a b) = 2^(fullCycle p).card := by
  classical
  have hne : cycleIndex p a ≠ cycleIndex p b := fun he => h ((cycleIndex_eq p a b).mp he)
  let e : EqualWords p a b ≃ {f : (p.cycleFactorsFinset ⊕ Function.fixedPoints p) → Fin 2 //
      f (cycleIndex p a) = f (cycleIndex p b)} :=
    Equiv.subtypeEquiv (wordEquiv p) (fun x => by
      change (x.val a = x.val b) ↔ _
      rw [fixedWord_values, fixedWord_values])
  have he := Fintype.card_congr ((wordEquiv (d := 2) p).trans
    ((twoColorsEquiv _ _ hne).trans (Equiv.prodCongr (Equiv.refl (Fin 2)) e.symm)))
  rw [card_fixed_words, Fintype.card_prod, Fintype.card_fin] at he
  exact he.symm

private lemma sign_of_fullCycle {n : ℕ} (p : G n) :
    Equiv.Perm.sign p = (-1 : ℤˣ) ^ (n + (fullCycle p).card) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have h := Finset.card_le_univ p.support
  simp only [Fintype.card_fin] at h
  have he : n + (fullCycle p).card = (p.support.card + p.cycleType.card) + 2*(n-p.support.card) := by
    simp only [fullCycle, Multiset.card_add, Multiset.card_replicate]
    omega
  rw [he, pow_add (-1 : ℤˣ) (p.support.card + p.cycleType.card), pow_mul]
  norm_num

private lemma cycle_count_swap {n : ℕ} (p : G n) (a b : Fin n) (hne : a ≠ b) :
    if p.SameCycle a b then (fullCycle (p * swap a b)).card = (fullCycle p).card + 1
    else (fullCycle (p * swap a b)).card + 1 = (fullCycle p).card := by
  classical
  let q := p * swap a b
  have heq : Fintype.card (EqualWords p a b) = Fintype.card (EqualWords q a b) :=
    Fintype.card_congr (swapEqualWords p a b)
  have hne' : (fullCycle p).card ≠ (fullCycle q).card := by
    intro h
    have he : Equiv.Perm.sign p = Equiv.Perm.sign q := by rw [sign_of_fullCycle, sign_of_fullCycle, h]
    change sign p = sign (p * swap a b) at he
    rw [map_mul, Equiv.Perm.sign_swap hne] at he
    have : (1 : ℤˣ) = -1 := by
      exact (mul_left_cancel (a := Equiv.Perm.sign p) (show _ * 1 = _ * _ by simpa only [mul_one] using he))
    norm_num at this
  have hinj := pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide : (2 : ℕ) ≠ 1)
  by_cases hp : p.SameCycle a b <;> by_cases hq : q.SameCycle a b
  · exact (hne' (hinj (by rwa [equalWords_card_same p a b hp, equalWords_card_same q a b hq] at heq))).elim
  · rw [if_pos hp]
    change (fullCycle q).card = _
    apply hinj
    dsimp only
    rw [pow_succ', ← equalWords_card_same p a b hp, heq, equalWords_card_distinct q a b hq]
  · rw [if_neg hp]
    change (fullCycle q).card + 1 = _
    apply hinj
    dsimp only
    rw [pow_succ', ← equalWords_card_same q a b hq, ← heq, equalWords_card_distinct p a b hp]
  · exact (hne' (hinj (by dsimp only; rw [← equalWords_card_distinct p a b hp, ← equalWords_card_distinct q a b hq, heq]))).elim

end ShiftedPowerExpansion

namespace MarkedStarWords
open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

private lemma formPerm_append_from_last (xs ys : List α) (x y : α) :
    ((xs ++ [x]) ++ y :: ys).formPerm =
      (xs ++ [x]).formPerm * swap x y * (y :: ys).formPerm := by
  induction xs with
  | nil => simp [List.formPerm_cons_cons]
  | cons t xs ih =>
    cases xs with
    | nil => simp [List.formPerm_cons_cons, mul_assoc]
    | cons a xs =>
      change (t :: ((a :: xs) ++ [x]) ++ y :: ys).formPerm = _
      simpa only [List.append_assoc, List.cons_append, List.formPerm_cons_cons, mul_assoc] using
        congrArg (fun p : Perm α => swap t a * p) ih

private lemma formPerm_concatLast_mul_swap (xs ys : List α) (x y : α)
    (hx : x ∉ ys ++ [y]) :
    (xs ++ [x]).formPerm * (ys ++ [y]).formPerm * swap x y =
      ((xs ++ [x]) ++ ys ++ [y]).formPerm := by
  obtain ⟨z, zs, hz⟩ : ∃ z zs, ys ++ [y] = z :: zs := by
    cases ys with
    | nil => exact ⟨y, [], rfl⟩
    | cons z zs => exact ⟨z, zs ++ [y], rfl⟩
  have hfix : (ys ++ [y]).formPerm x = x := List.formPerm_apply_of_notMem hx
  have hlast : (ys ++ [y]).formPerm y = z := by
    cases ys with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hz
      simp [hz.1]
    | cons a as =>
      have he : a = z := by simpa only [List.cons_append, List.cons.injEq] using (List.cons.inj (by simpa only [List.cons_append] using hz)).1
      simpa [he] using List.formPerm_cons_concat_apply_last a y as
  calc
    (xs ++ [x]).formPerm * (ys ++ [y]).formPerm * swap x y =
        (xs ++ [x]).formPerm * swap x z * (ys ++ [y]).formPerm := by
      rw [mul_assoc, mul_swap_eq_swap_mul, hfix, hlast, ← mul_assoc]
    _ = ((xs ++ [x]) ++ ys ++ [y]).formPerm := by
      rw [List.append_assoc, hz, formPerm_append_from_last]

private lemma formPerm_move_head (z : α) (xs : List α) (hd : (z :: xs).Nodup) :
    (xs ++ [z]).formPerm = (z :: xs).formPerm := by
  simpa [List.rotate_cons_succ] using List.formPerm_rotate (z :: xs) hd 1

private lemma formPerm_disjoint_lists {xs ys : List α} (h : xs.Disjoint ys) :
    Equiv.Perm.Disjoint xs.formPerm ys.formPerm := by
  intro a
  by_cases ha : a ∈ xs
  · exact Or.inr (ys.formPerm_apply_of_notMem (fun hb => h ha hb))
  · exact Or.inl (xs.formPerm_apply_of_notMem ha)

/-- Multiplying on the right by a star transposition splits the pivot cycle at its other endpoint. -/
private lemma formPerm_split_at (z a : α) (pre post : List α)
    (hd : (z :: pre ++ a :: post).Nodup) :
    (z :: pre ++ a :: post).formPerm * swap z a =
      (z :: post).formPerm * (a :: pre).formPerm := by
  have hza : z ∉ pre ++ [a] := fun h => hd.notMem (by
    rcases List.mem_append.mp h with hp | hp
    · exact List.mem_append.mpr (.inl hp)
    · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp hp)))))
  have hpre : (a :: pre).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, hd.tail.of_append_left⟩
    exact fun hm => (List.nodup_append.mp hd.tail).2.2 a hm a (by simp) rfl
  have hpost : (z :: post).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hd.notMem (by simp [h]), hd.tail.of_append_right.tail⟩
  symm
  apply (mul_left_inj (swap z a)).mp
  rw [show (z :: pre ++ a :: post).formPerm * swap z a * swap z a = (z :: pre ++ a :: post).formPerm by simp [mul_assoc], ← formPerm_move_head z post hpost,
    ← formPerm_move_head a pre hpre, formPerm_concatLast_mul_swap post pre z a hza]
  have hh : (z :: pre ++ a :: post).rotate ((pre ++ [a]).length + 1) = (post ++ [z]) ++ pre ++ [a] := by
    rw [show (z :: pre ++ a :: post) = (z :: pre ++ [a]) ++ post by simp]
    rw [show (pre ++ [a]).length + 1 = (z :: pre ++ [a]).length from rfl]
    rw [List.rotate_eq_drop_append_take (by simp), List.drop_left, List.take_append_length]
    simp [List.append_assoc]
  rw [← hh, List.formPerm_rotate _ hd]

end MarkedStarWords

namespace MarkedStarWords

variable {α : Type*}

/-- A first occurrence pushes the next fresh label onto the pivot cycle. A repeat pops
through its previous occurrence and closes a cycle. The final pop closes the pivot cycle. -/
private inductive StackRun : List α → List α → List ℤ → List α → Prop where
  | finish (stack : List α) : StackRun [] stack [-((stack.length : ℤ)+1)] []
  | push {a : α} {todo stack word : List α} {ops : List ℤ} :
      StackRun todo (a :: stack) ops word → StackRun (a :: todo) stack (1 :: ops) (a :: word)
  | pop {a : α} {todo pre post word : List α} {ops : List ℤ} :
      StackRun todo post ops word →
      StackRun todo (pre ++ a :: post) (-((pre.length : ℤ)+1) :: ops) (a :: word)

private def legalScript (todo stack : ℕ) (ops : List ℤ) : Prop :=
  ops.count 1 = todo ∧ (∀ x ∈ ops, x = 1 ∨ x < 0) ∧
    ops.sum = -((stack : ℤ)+1) ∧ ∀ j < ops.length, -(stack : ℤ) ≤ (ops.take j).sum

private lemma legalScript_suffix {todo stack stack' : ℕ} {ops : List ℤ} {x : ℤ}
    (h : legalScript todo stack (x :: ops)) (hx : (stack' : ℤ) = (stack : ℤ) + x) :
    legalScript (if x = 1 then todo-1 else todo) stack' ops := by
  obtain ⟨hn, hall, hs, hprefix⟩ := h
  refine ⟨?_, fun y hy => hall y (by simp [hy]), ?_, ?_⟩
  · simp only [List.count_cons, beq_iff_eq] at hn
    by_cases he : x = 1 <;> simp only [he, if_true, if_false] at hn ⊢ <;> omega
  · simp only [List.sum_cons] at hs
    omega
  · intro j hj
    have hi := hprefix (j+1) (by simp; omega)
    simp only [List.take_succ_cons, List.sum_cons] at hi
    omega

private lemma script_realizable (todo stack : List α) (ops : List ℤ)
    (h : legalScript todo.length stack.length ops) : ∃ word, StackRun todo stack ops word := by
  induction ops generalizing todo stack with
  | nil => simp [legalScript] at h; omega
  | cons x ops ih =>
    obtain rfl | hneg := h.2.1 x (by simp)
    · cases todo with
      | nil => simp [legalScript] at h
      | cons a todo =>
        obtain ⟨w, hw⟩ := ih todo (a :: stack) (by
          have hh := legalScript_suffix h (stack' := (a :: stack).length) (by simp)
          simpa using hh)
        exact ⟨a :: w, .push hw⟩
    · cases ops with
      | nil =>
        have ht : todo = [] := by
          have := h.1
          simp only [List.count_cons, List.count_nil, beq_iff_eq] at this
          simpa [show x ≠ 1 by omega, eq_comm] using this.symm
        have hx : x = -((stack.length : ℤ)+1) := by simpa using h.2.2.1
        subst todo x
        exact ⟨[], .finish _⟩
      | cons y ops =>
        have hlen : -(stack.length : ℤ) ≤ x := by
          simpa using h.2.2.2 1 (by simp)
        let k := (-x).toNat - 1
        have hk : k < stack.length := by dsimp [k]; omega
        let pre := stack.take k
        let a := stack[k]
        let post := stack.drop (k+1)
        have hsplit : pre ++ a :: post = stack := by
          rw [show pre ++ a :: post = (stack.take k ++ [stack[k]]) ++ stack.drop (k+1) by simp [pre,a,post]]
          rw [List.take_append_getElem, List.take_append_drop]
        have hpre : (pre.length : ℤ)+1 = -x := by
          simp only [pre, List.length_take, min_eq_left hk.le, k]
          omega
        have hpost : (post.length : ℤ) = (stack.length : ℤ) + x := by
          simp only [post, List.length_drop, k]
          omega
        obtain ⟨w, hw⟩ := ih todo post (by
          have hh := legalScript_suffix h hpost
          simpa [show x ≠ 1 by omega] using hh)
        refine ⟨a :: w, ?_⟩
        rw [← hsplit, show x = -((pre.length : ℤ)+1) by omega]
        exact .pop hw

private lemma script_word_length {todo stack : List α} {ops : List ℤ} {word : List α}
    (h : StackRun todo stack ops word) : ops.length = word.length+1 := by
  induction h <;> simp_all

private lemma script_good {todo stack : List α} {ops : List ℤ} {word : List α}
    (h : StackRun todo stack ops word) : legalScript todo.length stack.length ops := by
  induction h with
  | finish stack =>
    have hneg : -((stack.length : ℤ)+1) < 0 := by omega
    refine ⟨?_, ?_, by simp, ?_⟩
    · simp only [List.count_cons, List.count_nil, beq_iff_eq,
        show -((stack.length : ℤ)+1) ≠ 1 by omega, if_false, Nat.add_zero, List.length_nil]
    · intro x hx
      simp only [List.mem_singleton] at hx
      exact .inr (hx ▸ hneg)
    intro j hj
    have hj0 : j = 0 := by simp only [List.length_singleton] at hj; omega
    subst j
    simp
  | push h ih =>
    obtain ⟨hn, hall, hs, hpre⟩ := ih
    refine ⟨by simp [hn], by simpa using hall, by simp at hs ⊢; omega, ?_⟩
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      have hh := hpre j (by simpa using hj)
      simp at hh ⊢
      omega
  | @pop a todo pre post word ops h ih =>
    obtain ⟨hn, hall, hs, hpre⟩ := ih
    have hneg : -((pre.length : ℤ)+1) < 0 := by omega
    refine ⟨?_, ?_, by simp at hs ⊢; omega, ?_⟩
    · simpa only [List.count_cons, beq_iff_eq, show -((pre.length : ℤ)+1) ≠ 1 by omega, if_false, Nat.add_zero] using hn
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr hneg
      · exact hall x hx
    · intro j hj
      cases j with
      | zero => simp <;> omega
      | succ j =>
        have hh := hpre j (by simpa using hj)
        simp at hh ⊢
        omega

end MarkedStarWords

namespace MarkedStarWords

variable {α : Type*} [DecidableEq α]

private def newLabels (seen : Finset α) : List α → List α
  | [] => []
  | a :: word => if a ∈ seen then newLabels seen word else a :: newLabels (insert a seen) word

private lemma run_newLabels {todo stack : List α} {ops : List ℤ} {word : List α}
    (hr : StackRun todo stack ops word) (seen : Finset α) (hd : todo.Nodup)
    (ht : ∀ a ∈ todo, a ∉ seen) (hs : ∀ a ∈ stack, a ∈ seen) :
    newLabels seen word = todo := by
  induction hr generalizing seen with
  | finish => rfl
  | @push a todo stack word ops hr ih =>
    have ha := ht a (by simp)
    rw [newLabels, if_neg ha, ih]
    · exact hd.tail
    · intro b hb
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun he => hd.notMem (he ▸ hb), ht b (by simp [hb])⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · exact Finset.mem_insert_of_mem (hs b hb)
  | @pop a todo pre post word ops hr ih =>
    rw [newLabels, if_pos (hs a (by simp)), ih seen hd ht]
    exact fun b hb => hs b (by simp [hb])

private def decodeScript (todo stack : List α) : List ℤ → Option (List α)
  | [] => none
  | x :: ops =>
    if x = 1 then
      match todo with
      | [] => none
      | a :: rest => (decodeScript rest (a :: stack) ops).map (a :: ·)
    else if ops.isEmpty then some []
    else
      let k := (-x).toNat - 1
      (stack[k]?).bind fun a => (decodeScript todo (stack.drop (k+1)) ops).map (a :: ·)

private lemma decodeScript_run {todo stack word : List α} {ops : List ℤ}
    (hr : StackRun todo stack ops word) : decodeScript todo stack ops = some word := by
  induction hr with
  | finish stack =>
    have hn : -((stack.length : ℤ)+1) ≠ 1 := by omega
    rw [decodeScript, if_neg hn]
    rfl
  | push hr ih => simp [decodeScript, ih]
  | @pop a todo pre post word ops hr ih =>
    have hn : -((pre.length : ℤ)+1) ≠ 1 := by omega
    have hne : ops ≠ [] := by
      have h := script_word_length hr
      intro he
      simp [he] at h
    have hk : (-( -((pre.length : ℤ)+1))).toNat - 1 = pre.length := by omega
    have hget : (pre ++ a :: post)[pre.length]? = some a := by
      rw [List.getElem?_eq_getElem (by simp), List.getElem_append_right le_rfl]
      simp
    have hdrop : (pre ++ a :: post).drop (pre.length+1) = post := by
      rw [show pre ++ a :: post = (pre ++ [a]) ++ post by simp]
      exact List.drop_left' (by simp)
    simp only [decodeScript, hn, if_false, List.isEmpty_eq_false_iff.mpr hne, hk, hget,
      hdrop, ih, Option.map_some]
    rfl

private def encodeWord (seen : Finset α) (stack : List α) : List α → List ℤ
  | [] => [-((stack.length : ℤ)+1)]
  | a :: word =>
    if a ∈ seen then
      let k := stack.idxOf a
      (-((k : ℤ)+1)) :: encodeWord seen (stack.drop (k+1)) word
    else 1 :: encodeWord (insert a seen) (a :: stack) word

private lemma encodeWord_run {todo stack word : List α} {ops : List ℤ}
    (hr : StackRun todo stack ops word) (seen : Finset α) (hd : (todo ++ stack).Nodup)
    (ht : ∀ a ∈ todo, a ∉ seen) (hs : ∀ a ∈ stack, a ∈ seen) :
    encodeWord seen stack word = ops := by
  induction hr generalizing seen with
  | finish => rfl
  | @push a todo stack word ops hr ih =>
    rw [encodeWord, if_neg (ht a (by simp)), ih]
    · exact (List.perm_middle (a := a) (l₁ := todo) (l₂ := stack)).nodup_iff.mpr hd
    · intro b hb
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun he => hd.notMem (by simp [he ▸ hb]), ht b (by simp [hb])⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · exact Finset.mem_insert_of_mem (hs b hb)
  | @pop a todo pre post word ops hr ih =>
    have ha : a ∉ pre := fun hm => (List.nodup_append.mp hd.of_append_right).2.2 a hm a (by simp) rfl
    have hidx : (pre ++ a :: post).idxOf a = pre.length := by
      rw [List.idxOf_append_of_notMem ha, List.idxOf_cons_self, Nat.add_zero]
    have hdrop : (pre ++ a :: post).drop (pre.length+1) = post := by
      rw [show pre ++ a :: post = (pre ++ [a]) ++ post by simp]
      exact List.drop_left' (by simp)
    rw [encodeWord, if_pos (hs a (by simp)), hidx]
    dsimp only
    rw [hdrop, ih seen]
    · exact List.Nodup.sublist (((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).append_left _) hd
    · exact ht
    · exact fun b hb => hs b (by simp [hb])

end MarkedStarWords

namespace MarkedStarWords
open Equiv Equiv.Perm

variable {α : Type*} [DecidableEq α]

private def blockProduct (blocks : List (List α)) : Perm α := (blocks.map List.formPerm).prod

private lemma blockProduct_cons (xs : List α) (blocks : List (List α)) :
    blockProduct (xs :: blocks) = xs.formPerm * blockProduct blocks := rfl

private lemma blockProduct_fixed (blocks : List (List α)) (a : α) (ha : a ∉ blocks.flatten) :
    blockProduct blocks a = a := by
  induction blocks with
  | nil => rfl
  | cons xs rest ih =>
    rw [blockProduct_cons, mul_apply, ih, List.formPerm_apply_of_notMem]
    · exact fun hx => ha (by simp [hx])
    · exact fun hx => ha (by simp [hx])

private lemma formPerm_disjoint_block (xs : List α) (rest : List (List α))
    (h : xs.Disjoint rest.flatten) : Equiv.Perm.Disjoint xs.formPerm (blockProduct rest) := by
  intro a
  by_cases ha : a ∈ xs
  · exact Or.inr (blockProduct_fixed rest a (fun hb => h ha hb))
  · exact Or.inl (xs.formPerm_apply_of_notMem ha)

private lemma blockProduct_cycleType [Fintype α] (blocks : List (List α))
    (hd : blocks.flatten.Nodup) :
    (blockProduct blocks).cycleType = ((blocks.map List.length : List ℕ) : Multiset ℕ).filter (1 < ·) := by
  induction blocks with
  | nil => simp [blockProduct]
  | cons l ls ih =>
    change (l ++ ls.flatten).Nodup at hd
    rw [blockProduct_cons, (formPerm_disjoint_block l ls (List.disjoint_iff_ne.mpr (List.nodup_append.mp hd).2.2)).cycleType_mul,
      ih hd.of_append_right]
    have hl : l.Nodup := hd.of_append_left
    change l.formPerm.cycleType + _ = Multiset.filter _ (l.length ::ₘ ↑(ls.map List.length))
    by_cases hn : 1 < l.length
    · have hc := (List.isCycle_formPerm hl hn).cycleType
      have hs := List.support_formPerm_of_nodup l hl (fun x hx => by simp [hx] at hn)
      rw [hc, hs, List.toFinset_card_of_nodup hl, Multiset.filter_cons_of_pos _ hn, Multiset.singleton_add]
    · rw [(List.formPerm_eq_one_iff l hl).mpr (by omega), Equiv.Perm.cycleType_one, zero_add,
        Multiset.filter_cons_of_neg _ hn]

private def starWord (z : α) (w : List α) : Perm α := (w.map (swap z)).prod

private lemma starWord_cons (z a : α) (w : List α) : starWord z (a :: w) = swap z a * starWord z w := rfl

private lemma formPerm_push (z a : α) (stack : List α) (h : (z :: a :: stack).Nodup) :
    (z :: stack).formPerm * swap z a = (z :: a :: stack).formPerm := by
  have hh := formPerm_split_at z a [] stack h
  simpa [mul_assoc] using (congrArg (· * swap z a) hh).symm

private def popSizes (ops : List ℤ) : List ℕ := ops.filterMap fun z => if z < 0 then some (-z).toNat else none

private lemma popSizes_push (ops : List ℤ) : popSizes (1 :: ops) = popSizes ops := by simp [popSizes]

private lemma popSizes_pop (n : ℕ) (ops : List ℤ) :
    popSizes (-((n : ℤ)+1) :: ops) = (n+1) :: popSizes ops := by
  have hn : -((n : ℤ)+1) < 0 := by omega
  simp only [popSizes, List.filterMap_cons, hn, if_true, neg_neg]
  have hcast : ((n : ℤ) + 1).toNat = n+1 := by omega
  rw [hcast]

private lemma stackRun_blocks {z : α} {todo stack word : List α} {ops : List ℤ}
    (hr : StackRun todo stack ops word) (hd : (z :: (todo ++ stack)).Nodup) :
    ∃ blocks : List (List α),
      blocks.flatten.Perm (z :: (todo ++ stack)) ∧
      (∀ xs ∈ blocks, xs ≠ []) ∧ blocks.map List.length = popSizes ops ∧
      (z :: stack).formPerm * starWord z word = blockProduct blocks := by
  induction hr with
  | finish stack =>
    refine ⟨[z :: stack], by simp, by simp, ?_, ?_⟩
    · rw [show [-((stack.length : ℤ)+1)] = -((stack.length : ℤ)+1) :: [] by rfl, popSizes_pop]
      rfl
    · simp [starWord, blockProduct]
  | @push a todo stack word ops hr ih =>
    have hperm : (z :: (todo ++ a :: stack)).Perm (z :: ((a :: todo) ++ stack)) :=
      (List.perm_middle (a := a) (l₁ := todo) (l₂ := stack)).cons z
    have hnd := hperm.nodup_iff.mpr hd
    obtain ⟨b, hf, hn, hs, hp⟩ := ih hnd
    refine ⟨b, hf.trans hperm, hn, by rw [popSizes_push, hs], ?_⟩
    rw [starWord_cons, ← mul_assoc, formPerm_push z a stack, hp]
    exact hd.sublist (List.Sublist.cons₂ z ((List.sublist_append_right _ _).cons₂ a))
  | @pop a todo pre post word ops hr ih =>
    have hsub : (z :: (todo ++ post)).Sublist (z :: (todo ++ (pre ++ a :: post))) :=
      ((List.sublist_cons_self _ _).trans (List.sublist_append_right _ _)).append_left _ |>.cons_cons _
    obtain ⟨b, hf, hn, hs, hp⟩ := ih (hd.sublist hsub)
    have hperm : ((a :: pre) ++ (z :: (todo ++ post))).Perm (z :: (todo ++ (pre ++ a :: post))) := by
      have h₁ : (((a :: pre) ++ (z :: todo)) ++ post).Perm (((z :: todo) ++ (a :: pre)) ++ post) :=
        List.perm_append_comm.append_right _
      have h₂ : ((z :: todo) ++ ((a :: pre) ++ post)).Perm (z :: (todo ++ (pre ++ a :: post))) :=
        ((List.perm_middle (a := a) (l₁ := pre) (l₂ := post)).symm.append_left todo).cons z
      exact (by simpa only [List.append_assoc, List.cons_append] using h₁.trans (by simpa only [List.append_assoc] using h₂))
    have hl := (List.nodup_append.mp (hperm.nodup_iff.mpr hd)).2.2
    refine ⟨(a :: pre) :: b, (hf.append_left (a :: pre)).trans hperm,
      ?_, by rw [popSizes_pop]; simp [hs], ?_⟩
    · intro xs hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact hn xs hx
    · have hnd : (z :: pre ++ a :: post).Nodup := hd.sublist
        ((List.sublist_append_right _ _).cons₂ z)
      have hc : Commute (z :: post).formPerm (a :: pre).formPerm := by
        apply (formPerm_disjoint_lists ?_).commute
        intro x hx hy
        exact hl x hy x (List.mem_cons.mpr ((List.mem_cons.mp hx).elim Or.inl
          (fun hm => Or.inr (List.mem_append.mpr (Or.inr hm))))) rfl
      have hsplit : (z :: (pre ++ a :: post)).formPerm * swap z a =
          (z :: post).formPerm * (a :: pre).formPerm := formPerm_split_at z a pre post hnd
      rw [starWord_cons, ← mul_assoc, hsplit, hc.eq, mul_assoc, hp, blockProduct_cons]

end MarkedStarWords

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm
open MarkedStarWords
attribute [local instance] Classical.propDecidable

private def fixesFresh {n : ℕ} (z : Fin n) (seen : Finset (Fin n)) (p : G n) : Prop :=
  ∀ a, a ≠ z → a ∉ seen → p a = a

private lemma fixesFresh_next {n : ℕ} (z a : Fin n) (seen : Finset (Fin n)) (p : G n)
    (h : fixesFresh z seen p) : fixesFresh z (insert a seen) (p * swap z a) := by
  intro b hb hseen
  have hb' : b ≠ a ∧ b ∉ seen := by simpa only [Finset.mem_insert, not_or] using hseen
  rw [mul_apply, swap_apply_of_ne_of_ne hb hb'.1, h b hb hb'.2]

private lemma differentCycle_fresh {n : ℕ} (z a : Fin n) (seen : Finset (Fin n)) (p : G n)
    (h : fixesFresh z seen p) (ha : a ≠ z) (hf : a ∉ seen) : ¬ p.SameCycle z a :=
  fun hp => ha (hp.symm.eq_of_left (h a ha hf))

private lemma cycle_count_starWord_bound {n : ℕ} (z : Fin n) (w : List (Fin n))
    (hw : z ∉ w) (seen : Finset (Fin n)) (p : G n) (hp : fixesFresh z seen p) :
    (fullCycle (p * starWord z w)).card + 2*(newLabels seen w).length ≤
      (fullCycle p).card + w.length := by
  induction w generalizing seen p with
  | nil => simp [starWord, newLabels]
  | cons a w ih =>
    have hna : a ≠ z := fun h => hw (by simp [h])
    have hstep := fixesFresh_next z a seen p hp
    have hc := cycle_count_swap p z a hna.symm
    have htail : z ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    simp only [starWord_cons, ← mul_assoc, List.length_cons, newLabels]
    by_cases ha : a ∈ seen
    · have he : insert a seen = seen := Finset.insert_eq_of_mem ha
      have hh := ih htail seen (p * swap z a) (he ▸ hstep)
      rw [if_pos ha]
      by_cases hsc : p.SameCycle z a <;> simp only [hsc, if_true, if_false] at hc <;> omega
    · simp only [if_neg ha, List.length_cons]
      have hh := ih htail (insert a seen) (p * swap z a) hstep
      have hsc := differentCycle_fresh z a seen p hp hna ha
      rw [if_neg hsc] at hc
      omega

private lemma cycleOf_stack {n : ℕ} (z a : Fin n) (stack : List (Fin n)) (q : G n)
    (hq : ∀ b ∈ z :: stack, q b = b) (ha : a ≠ z)
    (h : ((z :: stack).formPerm * q).SameCycle z a) : a ∈ stack := by
  have hd : Disjoint (z :: stack).formPerm q := by
    intro b
    by_cases hb : b ∈ z :: stack
    · exact .inr (hq b hb)
    · exact .inl (List.formPerm_apply_of_notMem hb)
  obtain ⟨i, hi⟩ := h
  rw [hd.commute.mul_zpow, mul_apply, zpow_apply_eq_self_of_apply_eq_self (hq z List.mem_cons_self)] at hi
  by_contra hm
  have hnm : a ∉ z :: stack := by simp [ha, hm]
  have haf := List.formPerm_apply_of_notMem hnm
  have hpa := zpow_apply_eq_self_of_apply_eq_self haf i
  exact ha (((((z :: stack).formPerm) ^ i).injective (hi.trans hpa.symm)).symm)

private lemma minimalWord_run {n : ℕ} (z : Fin n) (w : List (Fin n)) (hw : z ∉ w)
    (seen : Finset (Fin n)) (stack : List (Fin n)) (q : G n)
    (hs : (z :: stack).Nodup) (hsseen : ∀ a ∈ stack, a ∈ seen)
    (hq : ∀ a ∈ z :: stack, q a = a)
    (hf : fixesFresh z seen ((z :: stack).formPerm * q))
    (hmax : (fullCycle (((z :: stack).formPerm * q) * starWord z w)).card +
      2*(newLabels seen w).length = (fullCycle ((z :: stack).formPerm * q)).card + w.length) :
    ∃ ops, StackRun (newLabels seen w) stack ops w := by
  induction w generalizing seen stack q with
  | nil => exact ⟨_, .finish stack⟩
  | cons a w ih =>
    let p : G n := (z :: stack).formPerm * q
    have hna : a ≠ z := fun h => hw (by simp [h])
    have hn : z ∉ w := fun h => hw (List.mem_cons_of_mem _ h)
    have hstep := fixesFresh_next z a seen p hf
    have hc := cycle_count_swap p z a hna.symm
    change (fullCycle (p * starWord z (a :: w))).card + 2*(newLabels seen (a :: w)).length = _ at hmax
    change _ = (fullCycle p).card + _ at hmax
    simp only [starWord_cons, ← mul_assoc, List.length_cons, newLabels] at hmax
    by_cases ha : a ∈ seen
    · have hin : insert a seen = seen := Finset.insert_eq_of_mem ha
      have hstep' : fixesFresh z seen (p * swap z a) := hin ▸ hstep
      have hh := cycle_count_starWord_bound z w hn seen (p * swap z a) hstep'
      rw [if_pos ha] at hmax
      have hsc : p.SameCycle z a := by
        by_contra h
        rw [if_neg h] at hc
        omega
      rw [if_pos hsc] at hc
      have hmax' : (fullCycle ((p * swap z a) * starWord z w)).card + 2*(newLabels seen w).length =
          (fullCycle (p * swap z a)).card + w.length := by omega
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem (cycleOf_stack z a stack q hq hna hsc)
      have hd : q * swap z a = swap z a * q := by
        rw [mul_swap_eq_swap_mul, hq z (by simp), hq a (by simp)]
      let q' := (a :: pre).formPerm * q
      have hmul : p * swap z a = (z :: post).formPerm * q' := by
        have hsplit : (z :: (pre ++ a :: post)).formPerm * swap z a =
            (z :: post).formPerm * (a :: pre).formPerm := formPerm_split_at z a pre post hs
        change (z :: (pre ++ a :: post)).formPerm * q * swap z a =
          (z :: post).formPerm * ((a :: pre).formPerm * q)
        rw [mul_assoc _ q, hd, ← mul_assoc, hsplit, mul_assoc]
      have hs' : (z :: post).Nodup := List.nodup_cons.mpr
        ⟨fun h => hs.notMem (by simp [h]), hs.tail.of_append_right.tail⟩
      have hq' : ∀ b ∈ z :: post, q' b = b := by
        intro b hb
        have hb' : b ∈ z :: pre ++ a :: post := by
          rcases List.mem_cons.mp hb with rfl | hb <;> simp [*]
        have hdis : b ∉ a :: pre := by
          have hdis : (a :: pre).Disjoint (z :: post) := by
            intro x hx hy
            rcases List.mem_cons.mp hy with rfl | hy
            · apply hs.notMem
              rcases List.mem_cons.mp hx with h | h
              · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl h)))
              · exact List.mem_append.mpr (.inl h)
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hs.tail.of_append_right.notMem hy
              · exact (List.nodup_append.mp hs.tail).2.2 x hx x (by simp [hy]) rfl
          exact fun hm => hdis hm hb
        rw [show q' b = (a :: pre).formPerm (q b) by rfl, hq b hb', List.formPerm_apply_of_notMem hdis]
      obtain ⟨ops, hops⟩ := ih hn seen post q' hs' (fun b hb => hsseen b (by simp [hb]))
        hq' (hmul ▸ hstep') (hmul ▸ hmax')
      exact ⟨_, by rw [newLabels, if_pos ha]; exact .pop hops⟩
    · have hsc := differentCycle_fresh z a seen p hf hna ha
      rw [if_neg hsc] at hc
      simp only [if_neg ha, List.length_cons] at hmax
      have hmax' : (fullCycle ((p * swap z a) * starWord z w)).card +
          2*(newLabels (insert a seen) w).length = (fullCycle (p * swap z a)).card + w.length := by omega
      have hastack : a ∉ stack := fun h => ha (hsseen a h)
      have hs' : (z :: a :: stack).Nodup := List.nodup_cons.mpr
        ⟨by simp [hna.symm, hs.notMem], List.nodup_cons.mpr ⟨hastack, hs.tail⟩⟩
      have hfix : q a = a := by
        apply (z :: stack).formPerm.injective
        exact (hf a hna ha).trans ((z :: stack).formPerm_apply_of_notMem (by simp [hna, hastack])).symm
      have hq' : ∀ b ∈ z :: a :: stack, q b = b := by
        intro b hb
        rcases List.mem_cons.mp hb with he | hb
        · rw [he]; exact hq z (by simp)
        · rcases List.mem_cons.mp hb with he | hb
          · rw [he]; exact hfix
          · exact hq b (by simp [hb])
      have hd : q * swap z a = swap z a * q := by rw [mul_swap_eq_swap_mul, hq z (by simp), hfix]
      have hmul : p * swap z a = (z :: a :: stack).formPerm * q := by
        dsimp [p]
        rw [mul_assoc _ q, hd, ← mul_assoc, formPerm_push z a stack hs']
        rfl
      have hseen' : ∀ b ∈ a :: stack, b ∈ insert a seen := by
        simp only [List.mem_cons, Finset.mem_insert]
        exact fun b h => h.imp_right (hsseen b)
      obtain ⟨ops, hops⟩ := ih hn (insert a seen) (a :: stack) q hs' hseen' hq'
        (hmul ▸ hstep) (hmul ▸ hmax')
      exact ⟨_, by rw [newLabels, if_neg ha]; exact .push hops⟩

end ShiftedPowerExpansion

namespace MarkedStarWords

open scoped BigOperators

/-- The index of the first minimum of the prefix sums, with the final sum omitted. -/
private theorem firstMinimum {N : ℕ} (hN : 0 < N) (p : ℕ → ℤ) :
    ∃ i < N, (∀ j < N, p i ≤ p j) ∧ ∀ j < i, p i < p j := by
  classical
  let values := (Finset.range N).image p
  have hv : values.Nonempty := ⟨p 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hN)⟩
  let minVal := values.min' hv
  have hmin : minVal ∈ values := Finset.min'_mem _ _
  let indices := (Finset.range N).filter (fun j => p j = minVal)
  have hi : indices.Nonempty := by
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hmin
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, he⟩⟩
  let i := indices.min' hi
  have himem : i ∈ indices := Finset.min'_mem _ _
  obtain ⟨hir, hie⟩ := Finset.mem_filter.mp himem
  refine ⟨i, Finset.mem_range.mp hir, ?_, ?_⟩
  · intro j hj
    rw [hie]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem p (Finset.mem_range.mpr hj))
  · intro j hj
    have hjn : j < N := hj.trans (Finset.mem_range.mp hir)
    rw [hie]
    refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_image_of_mem p (Finset.mem_range.mpr hjn))) ?_
    intro h
    exact (not_le_of_gt hj) (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, h.symm⟩))

private def cyclicPrefix (N : ℕ) (p : ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i+j < N then p (i+j) - p i else p (i+j-N) - p i - 1

/-- A sequence of integers with total sum `-1` has exactly one rotation
whose proper prefix sums are all nonnegative. Here `p` stores the prefix sums. -/
theorem unique_good_rotation {N : ℕ} (hN : 0 < N) (p : ℕ → ℤ) :
    ∃! i : ℕ, i < N ∧ ∀ j < N, 0 ≤ cyclicPrefix N p i j := by
  obtain ⟨i, hi, hmin, hstrict⟩ := firstMinimum hN p
  refine ⟨i, ⟨hi, ?_⟩, ?_⟩
  · intro j hj
    unfold cyclicPrefix
    split
    · have := hmin (i+j) (by omega)
      omega
    · have := hstrict (i+j-N) (by omega)
      omega
  · intro t ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hp := hstrict t h
      have hg := ht.2 (i-t) (by omega)
      have he : t+(i-t) = i := by omega
      rw [cyclicPrefix, he, if_pos hi] at hg
      omega
    · have hp := hmin t ht.1
      have hg := ht.2 (N+i-t) (by omega)
      have he : t+(N+i-t) = N+i := by omega
      have hl : ¬ N+i < N := by omega
      rw [cyclicPrefix, he, if_neg hl, show N+i-N = i by omega] at hg
      omega

private lemma sum_take_drop (xs : List ℤ) (i : ℕ) :
    (xs.take i).sum + (xs.drop i).sum = xs.sum := by
  rw [← List.sum_append, List.take_append_drop]

private lemma sum_take_drop_interval (xs : List ℤ) (i j : ℕ) :
    ((xs.drop i).take j).sum = (xs.take (i+j)).sum - (xs.take i).sum := by
  have h := sum_take_drop (xs.drop i) j
  rw [List.drop_drop] at h
  have hi := sum_take_drop xs i
  have hij := sum_take_drop xs (i+j)
  omega

/-- The cyclic-prefix expression agrees with the prefix sum of a rotated list. -/
private lemma prefix_rotate (xs : List ℤ) (htotal : xs.sum = -1)
    (i j : ℕ) (hi : i < xs.length) (hj : j < xs.length) :
    ((xs.rotate i).take j).sum = cyclicPrefix xs.length (fun k => (xs.take k).sum) i j := by
  rw [List.rotate_eq_drop_append_take hi.le]
  unfold cyclicPrefix
  rw [List.take_append]
  by_cases h : i+j < xs.length
  · rw [if_pos h]
    have h' : j - (xs.drop i).length = 0 := by simp only [List.length_drop]; omega
    rw [h']
    simpa using sum_take_drop_interval xs i j
  · rw [if_neg h]
    have hfull : (xs.drop i).take j = xs.drop i := List.take_of_length_le (by simp only [List.length_drop]; omega)
    rw [hfull, List.sum_append, List.take_take]
    have he : min (j - (xs.drop i).length) i = i+j-xs.length := by
      simp only [List.length_drop]
      omega
    rw [he]
    have hs := sum_take_drop xs i
    dsimp only
    omega

/-- The cycle lemma for lists with total step `-1`. -/
theorem list_unique_rotation (xs : List ℤ) (htotal : xs.sum = -1) :
    ∃! i : ℕ, i < xs.length ∧ ∀ j < xs.length, 0 ≤ ((xs.rotate i).take j).sum := by
  have hN : 0 < xs.length := by
    cases xs with
    | nil => simp at htotal
    | cons => simp
  obtain ⟨i,hi,huniq⟩ := unique_good_rotation hN (fun k => (xs.take k).sum)
  refine ⟨i, ⟨hi.1, fun j hj => ?_⟩, ?_⟩
  · rw [prefix_rotate xs htotal i j hi.1 hj]
    exact hi.2 j hj
  · intro t ht
    exact huniq t ⟨ht.1, fun j hj => (prefix_rotate xs htotal t j ht.1 hj) ▸ ht.2 j hj⟩

end MarkedStarWords

namespace MarkedStarWords

private def StepWords (m : Multiset ℤ) : Type := {xs : List ℤ // (xs : Multiset ℤ) = m}

private def GoodStepWords (m : Multiset ℤ) : Type :=
  {xs : List ℤ // (xs : Multiset ℤ) = m ∧ ∀ j < xs.length, 0 ≤ (xs.take j).sum}

private lemma stepWords_length {m : Multiset ℤ} {xs : List ℤ} (hx : (xs : Multiset ℤ) = m) :
    xs.length = m.card := congrArg Multiset.card hx

private lemma stepWords_sum {m : Multiset ℤ} {xs : List ℤ} (hx : (xs : Multiset ℤ) = m) :
    xs.sum = m.sum := congrArg Multiset.sum hx

private lemma rotate_multiset (xs : List ℤ) (i : ℕ) : ((xs.rotate i : List ℤ) : Multiset ℤ) = xs :=
  Quot.sound ((List.IsRotated.perm ⟨i, rfl⟩).symm)

private lemma rotate_complement (xs : List ℤ) (i : ℕ) (hi : i ≤ xs.length) :
    (xs.rotate i).rotate (xs.length - i) = xs := by
  rw [List.rotate_rotate, Nat.add_sub_of_le hi, List.rotate_length]

private noncomputable def goodRotationEquiv (m : Multiset ℤ) (hm : m.sum = -1) :
    GoodStepWords m × Fin m.card ≃ StepWords m := by
  classical
  have hc : 0 < m.card := by
    by_contra! h
    simp [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at hm
  apply Equiv.ofBijective (fun ⟨xs, i⟩ => ⟨xs.val.rotate i, (rotate_multiset _ _).trans xs.prop.1⟩)
  constructor
  · rintro ⟨⟨xs, hxs, hgx⟩, i⟩ ⟨⟨ys, hys, hgy⟩, j⟩ he
    have h : xs.rotate i = ys.rotate j := congrArg Subtype.val he
    have hxl := stepWords_length hxs
    have hyl := stepWords_length hys
    let inv (k : Fin m.card) : ℕ := if k.val = 0 then 0 else m.card - k.val
    have hinv (k : Fin m.card) : inv k < m.card := by
      unfold inv
      split <;> omega
    have hundo (zs : List ℤ) (hzs : zs.length = m.card) (k : Fin m.card) :
        (zs.rotate k).rotate (inv k) = zs := by
      unfold inv
      split
      · rename_i hk
        simp [hk]
      · have hh : m.card - k.val = zs.length - k.val := by omega
        rw [hh]
        exact rotate_complement zs _ (by omega)
    have hrot := rotate_multiset xs i
    have htot := (stepWords_sum (hrot.trans hxs)).trans hm
    obtain ⟨t, ht, hu⟩ := list_unique_rotation (xs.rotate i) htot
    have hxi := hu (inv i) ⟨by simpa [hxl] using hinv i, by simpa [hundo xs hxl i, hxl] using hgx⟩
    have hyj := hu (inv j) ⟨by simpa [hxl] using hinv j, by simpa [h, hundo ys hyl j, hxl, hyl] using hgy⟩
    have heq : i = j := by
      apply Fin.ext
      have hij : inv i = inv j := hxi.trans hyj.symm
      unfold inv at hij
      split at hij <;> split at hij <;> omega
    subst j
    have hl : xs = ys := (hundo xs hxl i).symm.trans
      ((congrArg (fun zs : List ℤ => zs.rotate (inv i)) h).trans (hundo ys hyl i))
    subst ys
    rfl
  · rintro ⟨xs, hxs⟩
    have hxl := stepWords_length hxs
    obtain ⟨i, ⟨hi, hg⟩, _⟩ := list_unique_rotation xs ((stepWords_sum hxs).trans hm)
    by_cases h0 : i = 0
    · subst i
      exact ⟨⟨⟨xs, hxs, by simpa using hg⟩, ⟨0, hc⟩⟩, Subtype.ext (List.rotate_zero xs)⟩
    · refine ⟨⟨⟨xs.rotate i, (rotate_multiset _ _).trans hxs, by simpa using hg⟩,
        ⟨m.card - i, by omega⟩⟩, Subtype.ext ?_⟩
      change (xs.rotate i).rotate (m.card - i) = xs
      have hh : m.card - i = xs.length - i := by omega
      rw [hh]
      exact rotate_complement xs i hi.le

private lemma card_goodRotationEquiv (m : Multiset ℤ) (hm : m.sum = -1) :
    Nat.card (GoodStepWords m) * m.card = Nat.card (StepWords m) := by
  have h := Nat.card_congr (goodRotationEquiv m hm)
  rwa [Nat.card_prod, Nat.card_fin] at h

end MarkedStarWords

namespace MarkedStarWords
open scoped BigOperators

private lemma count_ofFn_fiber (n : ℕ) (f : Fin n → ℤ) (z : ℤ) :
    Fintype.card {a // f a = z} = (List.ofFn f).count z := by
  classical
  rw [Fintype.card_subtype, List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).sublist List.filter_sublist),
      List.toFinset_filter]
  have hu : (List.finRange n).toFinset = Finset.univ := by ext; simp
  simp [hu]

private lemma exists_perm_of_perm_ofFn {n : ℕ} (f g : Fin n → ℤ)
    (h : (List.ofFn f).Perm (List.ofFn g)) : ∃ s : Equiv.Perm (Fin n), g ∘ s = f := by
  classical
  let e (z : ℤ) : {a // f a = z} ≃ {a // g a = z} := Fintype.equivOfCardEq (by
    rw [count_ofFn_fiber, count_ofFn_fiber, h.count_eq])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

private noncomputable def orbitWords (m : Multiset ℤ) (f : Fin m.card → ℤ)
    (hf : ((List.ofFn f) : Multiset ℤ) = m) :
    MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f ≃ StepWords m := by
  classical
  have hwmem (g : MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f) :
      ((List.ofFn g.val) : Multiset ℤ) = m := by
    obtain ⟨p, hp⟩ := MulAction.mem_orbit_iff.mp g.prop
    rw [← hp]
    have hh := (DomMulAct.mk.symm p).ofFn_comp_perm f
    have hsmul : p • f = f ∘ ⇑(DomMulAct.mk.symm p) := funext fun i => by
      simp [DomMulAct.smul_apply, Equiv.Perm.smul_def]
    rw [hsmul]
    exact (Multiset.coe_eq_coe.mpr hh).trans hf
  apply Equiv.ofBijective (fun g => ⟨List.ofFn g.val, hwmem g⟩)
  constructor
  · intro a b hab
    apply Subtype.ext
    exact List.ofFn_injective (congrArg Subtype.val hab)
  · rintro ⟨ys, hys⟩
    let e : Fin m.card ≃ Fin ys.length := finCongr (stepWords_length hys).symm
    let g (i : Fin m.card) := ys.get (e i)
    have hw : List.ofFn g = ys := by
      apply List.ext_getElem
      · simpa using (stepWords_length hys).symm
      · intro i hi hi'
        simp [g, e, List.getElem_ofFn]
    have hp : (List.ofFn g).Perm (List.ofFn f) := by
      apply Multiset.coe_eq_coe.mp
      rw [hw, hys, hf]
    obtain ⟨p, h⟩ := exists_perm_of_perm_ofFn g f hp
    have hmem : g ∈ MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f :=
      MulAction.mem_orbit_iff.mpr ⟨DomMulAct.mk p, by
        ext i
        simpa [DomMulAct.smul_apply, Equiv.Perm.smul_def] using congrFun h i⟩
    exact ⟨⟨g, hmem⟩, Subtype.ext hw⟩

private lemma card_stepWords (m : Multiset ℤ) :
    Nat.card (StepWords m) * (∏ z ∈ m.toFinset, (m.count z).factorial) = m.card.factorial := by
  classical
  let f (i : Fin m.card) := m.toList.get ((finCongr (by simp : m.card = m.toList.length)) i)
  have hf : List.ofFn f = m.toList := by
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp [f, List.getElem_ofFn]
  have hfm : ((List.ofFn f) : Multiset ℤ) = m := by rw [hf, Multiset.coe_toList]
  letI : Fintype (DomMulAct (Equiv.Perm (Fin m.card))) := Fintype.ofEquiv _ DomMulAct.mk
  letI : Fintype (MulAction.orbit (DomMulAct (Equiv.Perm (Fin m.card))) f) := (Finite.finite_mulAction_orbit (M := DomMulAct (Equiv.Perm (Fin m.card))) f).fintype
  letI : Fintype (MulAction.stabilizer (DomMulAct (Equiv.Perm (Fin m.card))) f) := Fintype.ofFinite _
  rw [← Nat.card_congr (orbitWords m f hfm), Nat.card_eq_fintype_card]
  have he : (MulAction.stabilizer (DomMulAct (Equiv.Perm (Fin m.card))) f) ≃
      {g : Equiv.Perm (Fin m.card) // f ∘ g = f} :=
    Equiv.subtypeEquiv DomMulAct.mk.symm (fun _ => DomMulAct.mem_stabilizer_iff)
  have hstabs := Fintype.card_congr he
  rw [DomMulAct.stabilizer_card'] at hstabs
  have himage : Finset.univ.image f = m.toFinset := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset]
    exact List.mem_ofFn.symm.trans (congrArg (z ∈ ·) hfm).to_iff
  have hcount (z : ℤ) : Fintype.card {a // f a = z} = m.count z := by
    rw [count_ofFn_fiber, hf]
    simpa only [Multiset.coe_count] using congrArg (Multiset.count z) (Multiset.coe_toList m)
  simp only [himage, hcount] at hstabs
  rw [← hstabs, MulAction.card_orbit_mul_card_stabilizer_eq_card_group]
  exact (Fintype.card_congr DomMulAct.mk.symm).trans (by rw [Fintype.card_perm, Fintype.card_fin])

private lemma card_goodStepWords (m : Multiset ℤ) (hm : m.sum = -1) :
    Nat.card (GoodStepWords m) * (∏ z ∈ m.toFinset, (m.count z).factorial) = (m.card - 1).factorial := by
  have hc : 0 < m.card := by
    by_contra! h
    simp [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at hm
  apply Nat.eq_of_mul_eq_mul_right hc
  rw [Nat.mul_right_comm, card_goodRotationEquiv m hm, card_stepWords]
  have h := Nat.factorial_succ (m.card - 1)
  rwa [show m.card - 1 + 1 = m.card by omega, Nat.mul_comm] at h

end MarkedStarWords

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private lemma newLabels_mem {α : Type*} [DecidableEq α] (w : List α) (seen : Finset α) (x : α) :
    x ∈ newLabels seen w ↔ x ∈ w ∧ x ∉ seen := by
  induction w generalizing seen with
  | nil => simp [newLabels]
  | cons a w ih =>
    by_cases ha : a ∈ seen
    · simp only [newLabels, ha, if_true, ih, List.mem_cons]
      constructor
      · rintro ⟨hx,hs⟩; exact ⟨.inr hx,hs⟩
      · rintro ⟨he | hx, hs⟩
        · exact (hs (he ▸ ha)).elim
        · exact ⟨hx, hs⟩
    · simp only [newLabels, ha, if_false, List.mem_cons, ih, Finset.mem_insert, not_or]
      constructor
      · rintro (rfl | ⟨hw,_,hs⟩)
        · exact ⟨.inl rfl, ha⟩
        · exact ⟨.inr hw, hs⟩
      · rintro ⟨he | hw, hs⟩
        · exact .inl he
        · by_cases he : x = a
          · exact .inl he
          · exact .inr ⟨hw,he,hs⟩

private lemma newLabels_nodup {α : Type*} [DecidableEq α] (w : List α) (seen : Finset α) :
    (newLabels seen w).Nodup := by
  induction w generalizing seen with
  | nil => simp [newLabels]
  | cons a w ih =>
    by_cases ha : a ∈ seen
    · simp [newLabels, ha, ih]
    · simp [newLabels, ha, ih, newLabels_mem]

private lemma positiveMultiset_recover (m : Multiset ℕ) (h : ∀ a ∈ m, 0 < a) :
    m = m.filter (1 < ·) + Multiset.replicate (m.sum - (m.filter (1 < ·)).sum) 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have hm := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    by_cases ha : 1 < a
    · rw [Multiset.filter_cons_of_pos _ ha, Multiset.sum_cons, Multiset.sum_cons, Nat.add_sub_add_left,
        Multiset.cons_add]
      exact congrArg (a ::ₘ ·) hm
    · obtain rfl : a = 1 := by have := h a (Multiset.mem_cons_self _ _); omega
      rw [Multiset.filter_cons_of_neg _ ha, Multiset.sum_cons]
      obtain ⟨r,hr⟩ := Multiset.le_iff_exists_add.mp (Multiset.filter_le (1 < ·) m)
      have hle : (m.filter (1 < ·)).sum ≤ m.sum := by
        have he := congrArg Multiset.sum hr
        simp only [Multiset.sum_add] at he
        omega
      rw [Nat.add_sub_assoc hle, Multiset.replicate_add, ← add_assoc,
        add_comm (m.filter _) (Multiset.replicate 1 1), add_assoc, ← hm]
      rfl

private lemma blockProduct_fullCycle {n : ℕ} (b : List (List (Fin n)))
    (hd : b.flatten.Nodup) (hlen : b.flatten.length = n) (hne : ∀ x ∈ b, x ≠ []) :
    fullCycle (blockProduct b) = b.map List.length := by
  let m : Multiset ℕ := b.map List.length
  have hpos : ∀ a ∈ m, 0 < a := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact List.length_pos_of_ne_nil (hne x hx)
  have hsum : m.sum = n := by simpa [m, List.length_flatten] using hlen
  have hc := blockProduct_cycleType b hd
  change (blockProduct b).cycleType = m.filter (1 < ·) at hc
  unfold fullCycle
  rw [← Equiv.Perm.sum_cycleType, hc]
  have he := (positiveMultiset_recover m hpos).symm
  rw [hsum] at he
  exact he

private def closingStep (n : ℕ) : ℤ := -(n : ℤ)

private def starSteps (s : ℕ) (type : Multiset ℕ) : Multiset ℤ :=
  Multiset.replicate s 1 + type.map closingStep

private lemma script_step_multiset {α : Type*} {todo stack w : List α} {ops : List ℤ}
    (hr : StackRun todo stack ops w) : (ops : Multiset ℤ) = starSteps todo.length (popSizes ops) := by
  induction hr with
  | finish stack =>
    rw [show [-((stack.length : ℤ)+1)] = -((stack.length : ℤ)+1) :: [] by rfl, popSizes_pop]
    simp [starSteps, closingStep, popSizes]
  | @push a todo stack word ops hr ih =>
    rw [popSizes_push, show ((1 :: ops : List ℤ) : Multiset ℤ) = 1 ::ₘ (ops : Multiset ℤ) from rfl, ih]
    simp [starSteps, Multiset.replicate_succ, Multiset.cons_add]
  | @pop a todo pre post w ops hr ih =>
    rw [popSizes_pop, show ((-((pre.length : ℤ)+1) :: ops : List ℤ) : Multiset ℤ) =
        -((pre.length : ℤ)+1) ::ₘ (ops : Multiset ℤ) from rfl, ih]
    change _ = Multiset.replicate todo.length 1 + Multiset.map closingStep ((pre.length+1) ::ₘ (popSizes ops : Multiset ℕ))
    rw [Multiset.map_cons, Multiset.add_cons]
    simp [starSteps, closingStep]

private lemma starSteps_popSizes (s : ℕ) (m : Multiset ℕ) (ops : List ℤ)
    (h : (ops : Multiset ℤ) = starSteps s m) (hpos : ∀ a ∈ m, 0 < a) :
    (popSizes ops : Multiset ℕ) = m := by
  have he : (popSizes ops : Multiset ℕ) = (ops : Multiset ℤ).filterMap
      (fun z => if z < 0 then some (-z).toNat else none) := rfl
  rw [he, h, starSteps, Multiset.filterMap_add]
  have ho (t : ℕ) : (Multiset.replicate t (1 : ℤ)).filterMap (fun z => if z < 0 then some (-z).toNat else none) = 0 := by
    induction t with
    | zero => simp
    | succ t ih => simp [Multiset.replicate_succ, ih]
  rw [ho, zero_add]
  clear h he
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := hpos a (Multiset.mem_cons_self _ _)
    have hf : (if closingStep a < 0 then some (-closingStep a).toNat else none) = some a := by
      simp [closingStep, ha]
    let f (z : ℤ) : Option ℕ := if z < 0 then some (-z).toNat else none
    have hstep := Multiset.filterMap_cons_some f (closingStep a) (m.map closingStep) (b := a) hf
    rw [Multiset.map_cons]
    change Multiset.filterMap f (closingStep a ::ₘ m.map closingStep) = a ::ₘ m
    rw [hstep]
    exact congrArg (a ::ₘ ·) (ih (fun b hb => hpos b (Multiset.mem_cons_of_mem hb)))

private lemma starSteps_sum (s : ℕ) (m : Multiset ℕ) : (starSteps s m).sum = (s : ℤ) - m.sum := by
  have he : (m.map closingStep).sum = -(m.sum : ℤ) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons n m ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons]
      simp only [closingStep, Nat.cast_add]
      omega
  simp [starSteps, he, sub_eq_add_neg]

private lemma starSteps_script {s : ℕ} {m : Multiset ℕ} {ops : List ℤ}
    (hop : (ops : Multiset ℤ) = starSteps s m) (hsmall : m.sum = s+1)
    (hgood : ∀ j < ops.length, 0 ≤ (ops.take j).sum) (hpos : ∀ a ∈ m, 0 < a) :
    legalScript s 0 ops := by
  refine ⟨?_, ?_, ?_, by simpa using hgood⟩
  · have he := congrArg (Multiset.count (1 : ℤ)) hop
    have hm : (1 : ℤ) ∉ m.map closingStep := by
      simp [Multiset.mem_map, closingStep]
      omega
    simpa [starSteps, Multiset.count_eq_zero_of_notMem hm] using he
  · intro x hx
    have hx' : x ∈ starSteps s m := hop ▸ (Multiset.mem_coe.mpr hx)
    rcases Multiset.mem_add.mp hx' with ha | ha
    · exact .inl (Multiset.eq_of_mem_replicate ha)
    · obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp ha
      exact .inr (by simpa [closingStep] using hpos _ hn)
  · have he := (stepWords_sum hop).trans (starSteps_sum s m)
    simp [hsmall] at he ⊢
    omega

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private def StarLists (s m : ℕ) : Type :=
  {w : List (Fin (s+1)) // w.length = m ∧ ∀ a, a ∈ w ↔ a ≠ 0}

private def LabelOrders (s : ℕ) : Type :=
  {xs : List (Fin (s+1)) // xs.Nodup ∧ ∀ a, a ∈ xs ↔ a ≠ 0}

private lemma labelOrder_length {s : ℕ} (l : LabelOrders s) : l.val.length = s := by
  have h : l.val.toFinset = Finset.univ.erase 0 := by
    ext a
    simp [l.prop.2]
  rw [← List.toFinset_card_of_nodup l.prop.1, h, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

private def nonzeroLabels (s : ℕ) : Fin s ≃ {a : Fin (s+1) // a ≠ 0} :=
  Equiv.ofBijective (fun a => ⟨a.succ, Fin.succ_ne_zero a⟩) ⟨
    fun _ _ h => Fin.succ_injective _ (congrArg Subtype.val h),
    fun ⟨a, ha⟩ => by
      refine Fin.cases ?_ (fun i => ?_) a ha
      · simp
      · exact fun h => ⟨i, rfl⟩⟩

private def labelPerms (s : ℕ) : Equiv.Perm (Fin s) ≃ LabelOrders s := by
  classical
  have hm (p : Equiv.Perm (Fin s)) : (List.ofFn (fun i => (p i).succ)).Nodup ∧
      ∀ a, a ∈ List.ofFn (fun i => (p i).succ) ↔ a ≠ 0 := by
    refine ⟨List.nodup_ofFn_ofInjective ((Fin.succ_injective _).comp p.injective), ?_⟩
    intro a
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact Fin.succ_ne_zero _
    · intro h
      let b := (nonzeroLabels s).symm ⟨a,h⟩
      exact ⟨p.symm b, by rw [p.apply_symm_apply]; exact congrArg Subtype.val ((nonzeroLabels s).apply_symm_apply ⟨a,h⟩)⟩
  apply Equiv.ofBijective (fun p => ⟨List.ofFn (fun i => (p i).succ), hm p⟩)
  constructor
  · intro p q h
    have he := List.ofFn_injective (congrArg Subtype.val h)
    apply Equiv.ext
    intro i
    exact Fin.succ_injective _ (congrFun he i)
  · intro w
    let l := w.val
    have hl : l.length = s := labelOrder_length w
    let get (i : Fin s) : Fin (s+1) := l.get (Fin.cast hl.symm i)
    have hget (i : Fin s) : get i ≠ 0 := (w.prop.2 _).mp (List.get_mem _ _)
    let g (i : Fin s) := (nonzeroLabels s).symm ⟨get i, hget i⟩
    have hg (i : Fin s) : (g i).succ = get i :=
      congrArg Subtype.val ((nonzeroLabels s).apply_symm_apply ⟨get i,hget i⟩)
    have hg_inj : Function.Injective g := by
      intro i j hij
      have he : get i = get j := (hg i).symm.trans ((congrArg Fin.succ hij).trans (hg j))
      apply Fin.ext
      exact (w.prop.1.getElem_inj_iff).mp he
    let p := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨p, Subtype.ext ?_⟩
    change List.ofFn (fun i => (g i).succ) = l
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hi'
      simp only [List.getElem_ofFn]
      exact hg _

private lemma labelOrders_card (s : ℕ) : Nat.card (LabelOrders s) = s.factorial := by
  rw [← Nat.card_congr (labelPerms s), Nat.card_perm, Nat.card_fin]

private abbrev MinimalLists (s m : ℕ) (type : Multiset ℕ) : Type :=
  {w : StarLists s m // fullCycle (starWord 0 w.val) = type}

private def starLabels {s m : ℕ} (w : StarLists s m) : LabelOrders s :=
  ⟨newLabels ∅ w.val, newLabels_nodup _ _, fun a => by simp [newLabels_mem, w.prop.2]⟩

private lemma starRun_fullCycle {s : ℕ} {l : LabelOrders s} {ops : List ℤ} {w : List (Fin (s+1))}
    (h : StackRun l.val [] ops w) : fullCycle (starWord 0 w) = popSizes ops := by
  have hnd : (0 :: (l.val ++ [])).Nodup := by
    simpa [l.prop.2] using l.prop.1
  obtain ⟨b,hf,hn,hs,hp⟩ := stackRun_blocks h hnd
  simp only [List.formPerm_singleton, one_mul] at hp
  have hlen : b.flatten.length = s+1 := hf.length_eq.trans (by simp [labelOrder_length l])
  rw [hp, blockProduct_fullCycle b (hf.nodup_iff.mpr hnd) hlen hn, hs]

private lemma minimalLists_run {s m : ℕ} {t : Multiset ℕ} (w : MinimalLists s m t)
    (hcnt : s+1+t.card = m+2) :
    StackRun (starLabels w.val).val [] (encodeWord ∅ [] w.val.val) w.val.val := by
  have hn : (0 : Fin (s+1)) ∉ w.val.val := by simp [w.val.prop.2]
  have hf : fixesFresh (0 : Fin (s+1)) ∅ ([0].formPerm * 1) := by simp [fixesFresh]
  have hmax : (fullCycle (([0].formPerm * 1) * starWord 0 w.val.val)).card +
      2*(newLabels ∅ w.val.val).length = (fullCycle ([0].formPerm * 1 : G (s+1))).card + w.val.val.length := by
    have hlen : (newLabels ∅ w.val.val).length = s := labelOrder_length (starLabels w.val)
    simp only [List.formPerm_singleton, mul_one, one_mul, w.prop, w.val.prop.1, hlen]
    simp only [fullCycle, cycleType_one, Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero,
      zero_add, Multiset.card_replicate]
    omega
  obtain ⟨t,ht⟩ := minimalWord_run 0 w.val.val hn ∅ [] 1 (by simp) (by simp) (by simp) hf hmax
  have he := encodeWord_run ht ∅ (by simpa using newLabels_nodup w.val.val ∅) (by simp) (by simp)
  rw [he]
  exact ht

private def minimalWordScripts (s m : ℕ) (t : Multiset ℕ)
    (hcnt : s+1+t.card = m+2) (hsum : t.sum = s+1) (hpos : ∀ a ∈ t, 0 < a) :
    MinimalLists s m t ≃ GoodStepWords (starSteps s t) × LabelOrders s := by
  classical
  let run (w : MinimalLists s m t) := minimalLists_run w hcnt
  let script (w : MinimalLists s m t) : GoodStepWords (starSteps s t) :=
    ⟨encodeWord ∅ [] w.val.val, by
      have hpops := (starRun_fullCycle (l := starLabels w.val) (run w)).symm.trans w.prop
      have ht := script_step_multiset (run w)
      rw [labelOrder_length (starLabels w.val), hpops] at ht
      exact ⟨ht, by simpa using (script_good (run w)).2.2.2⟩⟩
  apply Equiv.ofBijective (fun w => (script w, starLabels w.val))
  constructor
  · intro a b h
    have h₁ : (script a).val = (script b).val := congrArg (fun p => p.1.val) h
    have h₂ : (starLabels a.val).val = (starLabels b.val).val := congrArg (fun p => p.2.val) h
    have ha := decodeScript_run (run a)
    have hb := decodeScript_run (run b)
    change decodeScript _ [] (script a).val = _ at ha
    rw [h₁, h₂, hb] at ha
    exact Subtype.ext (Subtype.ext (Option.some.inj ha).symm)
  · rintro ⟨ops, labels⟩
    have he := starSteps_script ops.prop.1 hsum ops.prop.2 hpos
    obtain ⟨w, hw⟩ := script_realizable labels.val [] ops.val
      (by simpa only [labelOrder_length labels, List.length_nil] using he)
    have hlen := script_word_length hw
    have hlen' := stepWords_length ops.prop.1
    simp only [starSteps, Multiset.card_add, Multiset.card_replicate, Multiset.card_map] at hlen'
    have hl : w.length = m := by omega
    have hp := run_newLabels hw ∅ labels.prop.1 (by simp) (by simp)
    have hmem : ∀ a, a ∈ w ↔ a ≠ 0 := by
      intro a
      have he := newLabels_mem w ∅ a
      simpa [hp, labels.prop.2] using he.symm
    have hcycle := (starRun_fullCycle (l := labels) hw).trans (starSteps_popSizes s t ops.val ops.prop.1 hpos)
    let w' : MinimalLists s m t := ⟨⟨w, hl, hmem⟩, hcycle⟩
    refine ⟨w', Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      change encodeWord ∅ [] w = ops.val
      exact encodeWord_run hw ∅ (by simpa using labels.prop.1) (by simp) (by simp)
    · exact Subtype.ext hp

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private def cycleMultiplicity (t : Multiset ℕ) : ℕ := ∏ a ∈ t.toFinset, (t.count a).factorial

private lemma closingStep_injective : Function.Injective closingStep := by
  intro a b h
  unfold closingStep at h
  omega

private lemma one_not_closingStep (a : ℕ) : (1 : ℤ) ≠ closingStep a := by
  unfold closingStep
  omega

private lemma starSteps_multiplicity (s : ℕ) (t : Multiset ℕ) :
    (∏ z ∈ (starSteps s t).toFinset, ((starSteps s t).count z).factorial) =
      s.factorial * cycleMultiplicity t := by
  classical
  let I := t.toFinset.image closingStep
  have h1 : (1 : ℤ) ∉ I := by
    rintro h
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
    exact one_not_closingStep a he.symm
  have hcount1 : (starSteps s t).count 1 = s := by
    have hno : (1 : ℤ) ∉ t.map closingStep := by
      rintro he
      obtain ⟨a,ha,he⟩ := Multiset.mem_map.mp he
      exact one_not_closingStep a he.symm
    simp [starSteps, Multiset.count_eq_zero_of_notMem hno]
  have hc (a : ℕ) : (starSteps s t).count (closingStep a) = t.count a := by
    rw [starSteps, Multiset.count_add, Multiset.count_replicate, if_neg (one_not_closingStep a),
      Multiset.count_map_eq_count' _ _ closingStep_injective, zero_add]
  have hI : (starSteps s t).toFinset = (Multiset.replicate s (1 : ℤ)).toFinset ∪ I := by
    ext z
    simp [starSteps, I, Multiset.mem_add, Multiset.mem_map]
  have he : (∏ z ∈ I, ((starSteps s t).count z).factorial) = cycleMultiplicity t := by
    unfold I cycleMultiplicity
    rw [Finset.prod_image (fun _ _ _ _ h => closingStep_injective h)]
    simp [hc]
  cases s with
  | zero => simpa [hI] using he
  | succ s =>
    have hf : (Multiset.replicate (s+1) (1 : ℤ)).toFinset = {1} := by
      ext z
      simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
      exact ⟨And.right, fun hz => ⟨by omega, hz⟩⟩
    rw [hI, hf, Finset.singleton_union, Finset.prod_insert h1, hcount1, he]

private lemma minimalLists_card (s m : ℕ) (t : Multiset ℕ) (hcnt : s+1+t.card = m+2)
    (hsum : t.sum = s+1) (hpos : ∀ a ∈ t, 0 < a) :
    Nat.card (MinimalLists s m t) * cycleMultiplicity t = m.factorial := by
  rw [Nat.card_congr (minimalWordScripts s m t hcnt hsum hpos), Nat.card_prod, labelOrders_card, mul_assoc]
  have hn : (starSteps s t).sum = -1 := by rw [starSteps_sum, hsum]; push_cast; ring
  have h := card_goodStepWords (starSteps s t) hn
  rw [starSteps_multiplicity] at h
  convert h using 2
  simp only [starSteps, Multiset.card_add, Multiset.card_replicate, Multiset.card_map]
  omega

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open PowerSeries Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private def jucysPowers : (n : ℕ) → ℕ → A n
  | 0, _ => 0
  | n+1, m => firstJucys n ^ m + extendA n (jucysPowers n m)

private lemma logLinear_coeff {R : Type*} [Ring R] (a : R) (k : ℕ) :
    PowerSeries.coeff k (logLinear a) = (-1 : ℤ)^k • a^(k+1) := by
  rw [logLinear, PowerSeries.coeff_mk, neg_pow, mul_assoc, ← pow_succ, zsmul_eq_mul, Int.cast_pow]
  simp

private lemma jucysLog_coeff (n k : ℕ) :
    PowerSeries.coeff k (jucysLog n) = (-1 : ℤ)^k • jucysPowers n (k+1) := by
  induction n with
  | zero => simp [jucysLog, jucysPowers]
  | succ n ih => simp only [jucysLog, jucysPowers, map_add, PowerSeries.coeff_map,
      logLinear_coeff, ih, smul_add, map_zsmul]

private lemma jucysPowers_zero (n : ℕ) : jucysPowers n 0 = n • (1 : A n) := by
  induction n with
  | zero => simp [jucysPowers]
  | succ n ih => simp [jucysPowers, ih, add_nsmul, add_comm]

private lemma jucysPowers_character (L : YoungDiagram) (m : ℕ) :
    evaluateCharacter L (jucysPowers L.card m) =
      (∑ c ∈ L.cells, (content c : ℝ)^m) * character L 1 := by
  cases m with
  | zero =>
    have he := evaluateCharacter_basis L 1
    rw [map_one] at he
    rw [jucysPowers_zero, map_nsmul, he, nsmul_eq_mul]
    simp [YoungDiagram.card]
  | succ k =>
    have he := evaluateCharacter_jucysLog L k
    simp only [jucysLog_coeff, map_zsmul, map_sum, logLinear_coeff, ← Finset.smul_sum, smul_mul_assoc] at he
    have hn : (((-1 : ℤ)^k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k (by decide : (-1 : ℤ) ≠ 0)
    simp only [zsmul_eq_mul, mul_assoc] at he
    exact mul_left_cancel₀ hn he

private lemma firstJucys_pow_word (n m : ℕ) :
    firstJucys n ^ m = ∑ a : Fin m → Fin n,
      basis (n+1) (starWord 0 (List.ofFn fun j => (a j).succ)) := by
  classical
  induction m with
  | zero =>
    have : Unique (Fin 0 → Fin n) := inferInstance
    simp [starWord, ← MonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ', ih, firstJucys, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← map_mul]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin n)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro w _
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, starWord_cons, Fin.cons_zero,
      Fin.cons_succ]

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
open scoped Matrix
attribute [local instance] Classical.propDecidable

private lemma lr_one (n : ℕ) : leftRegular (1 : G n) = 1 := by
  ext i j
  simp [leftRegular, Matrix.one_apply]

private lemma lr_mul {n : ℕ} (p q : G n) : leftRegular (p * q) = leftRegular p * leftRegular q := by
  ext i j
  simp only [leftRegular, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc]

private lemma class_specht {d n : ℕ} (Y : Partition d n) (a p : G n) :
    spechtCharacter Y (a * p * a⁻¹) = spechtCharacter Y p := by
  let A := leftRegular a
  let B := leftRegular a⁻¹
  let P := spechtProjection Y
  let J := youngRightOperator Y
  have commJ (b : G n) : leftRegular b * J = J * leftRegular b := by
    ext i j
    have h : (leftRegular b * J) i j = J (b⁻¹ * i) j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (b⁻¹ * i)]
      · simp [leftRegular]
      · intro z _ hz
        have : i ≠ b * z := fun e => hz (by rw [e, inv_mul_cancel_left])
        simp [leftRegular, this]
      · simp
    rw [h, Matrix.mul_apply]
    simp only [leftRegular, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [J, youngRightOperator, Matrix.of_apply, inv_mul_eq_iff_eq_mul, mul_assoc]
  have hfix (b : G n) (x : EuclideanSpace ℂ (G n)) (hx : x ∈ spechtSpace Y) :
      Matrix.toEuclideanLin (leftRegular b) x ∈ spechtSpace Y := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨Matrix.toEuclideanLin (leftRegular b) y, ?_⟩
    change _ = Matrix.toEuclideanLin (leftRegular b) (Matrix.toEuclideanLin J y)
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      using congrArg (fun M => Matrix.toEuclideanLin M y) (commJ b).symm
  have fixed (b : G n) : P * leftRegular b * P = leftRegular b * P := by
    ext i j
    have hx := hfix b ((spechtSpace Y).starProjection (ket j)) (Submodule.coe_mem _)
    have h := congrArg (fun z : EuclideanSpace ℂ (G n) => z i)
      ((spechtSpace Y).starProjection_eq_self_iff.mpr hx)
    have hP (z : EuclideanSpace ℂ (G n)) : Matrix.toEuclideanLin P z =
        (spechtSpace Y).starProjection z := by
      have e : P = LinearMap.toMatrix (PiLp.basisFun 2 ℂ (G n)) (PiLp.basisFun 2 ℂ (G n))
          (spechtSpace Y).starProjection.toLinearMap := by
        ext r s
        simp [P, spechtProjection, LinearMap.toMatrix_apply, ket, EuclideanSpace.inner_single_left]
      rw [e]
      exact congrArg (fun L : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) => L z)
        (by rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, Matrix.toLin_toMatrix])
    have hent (M : Matrix (G n) (G n) ℂ) : Matrix.toEuclideanLin M (ket j) i = M i j := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, ket]
    rw [← hent (P * leftRegular b * P), ← hent (leftRegular b * P)]
    have hmul (M N : Matrix (G n) (G n) ℂ) (z : EuclideanSpace ℂ (G n)) :
        Matrix.toEuclideanLin (M * N) z = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N z) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    simpa only [hmul, hP] using h
  have adj (b : G n) : (leftRegular b)ᴴ = leftRegular b⁻¹ := by
    apply Matrix.ext
    intro i j
    have e : j = b * i ↔ i = b⁻¹ * j := by
      constructor <;> intro h <;> rw [h] <;> group
    rw [Matrix.conjTranspose_apply]
    simp only [leftRegular, Matrix.of_apply, e]
    split_ifs <;> simp
  have hcomm : Commute P A := by
    have h := congrArg Matrix.conjTranspose (fixed a⁻¹)
    simp only [Matrix.conjTranspose_mul, projection_adjoint, P, adj, inv_inv] at h
    change P * A = A * P
    rw [← fixed a, Matrix.mul_assoc]
    exact h.symm
  have hBA : B * A = 1 := by rw [← lr_mul, inv_mul_cancel, lr_one]
  have hBP : B * P = P * B := by
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simpa only [Matrix.conjTranspose_mul, projection_adjoint, P, A, adj] using h
  unfold spechtCharacter
  rw [lr_mul, lr_mul]
  change (A * leftRegular p * B * P).trace = _
  rw [Matrix.mul_assoc (A * leftRegular p), hBP, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ B, Matrix.mul_assoc A, ← Matrix.mul_assoc B, hBA, one_mul]

private lemma cycle_specht {d n : ℕ} (Y : Partition d n) {p w : G n}
    (h : fullCycle p = fullCycle w) : spechtCharacter Y p = spechtCharacter Y w := by
  have hc : p.cycleType = w.cycleType := by
    have := congrArg (Multiset.filter (fun k : ℕ => 1 < k)) h
    have hf (s : G n) : (fullCycle s).filter (fun k : ℕ => 1 < k) = s.cycleType := by
      have hfilter : (Multiset.replicate (n - s.support.card) 1).filter (fun k : ℕ => 1 < k) = 0 := by
        apply Multiset.filter_eq_nil.mpr
        intro k hk
        obtain rfl := Multiset.eq_of_mem_replicate hk
        exact lt_irrefl _
      rw [fullCycle, Multiset.filter_add, hfilter, add_zero]
      exact Multiset.filter_eq_self.mpr (fun _ h => Equiv.Perm.two_le_of_mem_cycleType h)
    simpa only [hf] using this
  obtain ⟨a, ha⟩ := isConj_iff.mp (Equiv.Perm.isConj_of_cycleType_eq hc)
  rw [← ha, class_specht]

private lemma real_character_in_class (L : YoungDiagram) (p : G L.card) :
    character L p = classCharacter L (fullCycle p) := by
  let S := (Finset.univ : Finset (G L.card)).filter (fun w => fullCycle w = fullCycle p)
  have hpos : S.card ≠ 0 := (Finset.card_pos.mpr ⟨p, by simp [S]⟩).ne'
  have heq : ∀ w ∈ S, character L w = character L p := by
    intro w hw
    exact congrArg Complex.re (cycle_specht (ownShape L) (Finset.mem_filter.mp hw).2)
  change _ = (∑ w ∈ S, character L w) / S.card
  rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast hpos)]

private abbrev row {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) (i : Fin n) : ℕ :=
  (e i).val.1

private abbrev col {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) (i : Fin n) : ℕ :=
  (e i).val.2

private lemma rowCol_injective {n : ℕ} {L : YoungDiagram} (e : Fin n ≃ L.cells) :
    Function.Injective (fun i => (row e i, col e i)) :=
  fun _ _ h => e.injective (Subtype.ext h)

/-- When the transported columns meet every row in distinct positions, the
resulting row-column incidences equal those of the original Young diagram. -/
private lemma rowcol_trivial {d n : ℕ} (Y : Partition d n) (a b : G n)
    (ha : a ∈ rowPermutations Y) (hb : b ∈ columnPermutations Y)
    (hab : (1 : G n) = 1 * a * b) : b = 1 := by
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  refine Equiv.ext fun i => ?_
  have h1 : a (b i) = i := by
    have h := congrArg (fun p : G n => p i) hab.symm
    simpa only [one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using h
  have hr := ha' (b i)
  rw [h1] at hr
  exact rowCol_injective (cellNumbering Y).symm (Prod.ext hr.symm (hb' i))

private lemma young_one_one {d n : ℕ} (Y : Partition d n) : youngRightOperator Y 1 1 = 1 := by
  have hr : (1 : G n) ∈ rowPermutations Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  have hc : (1 : G n) ∈ columnPermutations Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  unfold youngRightOperator
  rw [Matrix.of_apply, Finset.sum_eq_single_of_mem 1 hr]
  · rw [Finset.sum_eq_single_of_mem 1 hc]
    · simp
    · intro b hb hne
      exact if_neg (fun h => hne (rowcol_trivial Y 1 b hr hb h))
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    apply if_neg
    intro h
    have hb1 := rowcol_trivial Y a b ha hb h
    subst b
    exact hne (by simpa using h.symm)

private lemma specht_finrank_ne_zero {d n : ℕ} (Y : Partition d n) :
    Module.finrank ℂ (spechtSpace Y) ≠ 0 := by
  intro h0
  have hbot := Submodule.finrank_eq_zero.mp h0
  let v := Matrix.toEuclideanLin (youngRightOperator Y) (EuclideanSpace.single (1 : G n) (1 : ℂ))
  have hv : v ∈ spechtSpace Y := LinearMap.mem_range_self _ _
  rw [hbot, Submodule.mem_bot] at hv
  have h1 : v (1 : G n) = 1 := by
    simp [v, Matrix.toLpLin_apply, young_one_one]
  rw [hv] at h1
  simp at h1

private lemma spechtCharacter_one {d n : ℕ} (Y : Partition d n) :
    spechtCharacter Y 1 = (Module.finrank ℂ (spechtSpace Y) : ℂ) := by
  unfold spechtCharacter
  have hL : leftRegular (1 : G n) = 1 := by
    apply Matrix.ext
    intro g h
    simp [leftRegular, Matrix.one_apply]
  rw [hL, Matrix.one_mul]
  let K := spechtSpace Y
  let P : EuclideanSpace ℂ (G n) →ₗ[ℂ] EuclideanSpace ℂ (G n) := K.starProjection.toLinearMap
  have htrace : LinearMap.trace ℂ _ P = (Module.finrank ℂ K : ℂ) := by
    have hP : P = K.subtype ∘ₗ K.orthogonalProjectionOnto.toLinearMap := rfl
    rw [hP, LinearMap.trace_comp_comm']
    have hid : K.orthogonalProjectionOnto.toLinearMap ∘ₗ K.subtype = LinearMap.id := by
      ext x
      simp
    rw [hid, LinearMap.trace_id]
  rw [← htrace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (G n) ℂ)]
  simp [Matrix.trace, spechtProjection, P, K, ket, EuclideanSpace.basisFun_apply]

private lemma character_one_eq_dim (L : YoungDiagram) : character L 1 = dim L := by
  simpa [character, dim] using congrArg Complex.re (spechtCharacter_one (ownShape L))

private lemma dim_pos (L : YoungDiagram) : 0 < (dim L : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (specht_finrank_ne_zero (ownShape L))

private abbrev SurjWords (s m : ℕ) := {w : Fin m → Fin s // Function.Surjective w}

private def pointedWord {s m : ℕ} (w : Fin m → Fin s) : List (Fin (s+1)) :=
  List.ofFn fun i => (w i).succ

private def traceOn {n : ℕ} (L : YoungDiagram) (e : Fin n ↪ Fin L.card) : A n →+ ℝ :=
  (evaluateCharacter L).toAddMonoidHom.comp (MonoidAlgebra.mapDomainRingHom ℚ (viaEmbeddingHom e)).toAddMonoidHom

private lemma traceOn_basis {n : ℕ} (L : YoungDiagram) (e : Fin n ↪ Fin L.card) (p : G n) :
    traceOn L e (basis n p) = character L (p.viaEmbedding e) := by
  have he : MonoidAlgebra.mapDomainRingHom ℚ (viaEmbeddingHom e) (basis n p) =
      basis L.card (p.viaEmbedding e) := by simp [basis, MonoidAlgebra.of, viaEmbeddingHom_apply]
  change evaluateCharacter L (MonoidAlgebra.mapDomainRingHom ℚ (viaEmbeddingHom e) (basis n p)) = _
  rw [he, evaluateCharacter_basis]

private lemma viaEmbeddingHom_comp {i j k : ℕ} (e : Fin i ↪ Fin j) (f : Fin j ↪ Fin k) :
    viaEmbeddingHom (e.trans f) = (viaEmbeddingHom f).comp (viaEmbeddingHom e) := by
  ext p z : 2
  change (p.viaEmbedding (e.trans f)) z = ((p.viaEmbedding e).viaEmbedding f) z
  by_cases hz : z ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hz
    rw [viaEmbedding_apply]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y,rfl⟩ := hx
      rw [viaEmbedding_apply, show f (e y) = (e.trans f) y by rfl, viaEmbedding_apply]
      rfl
    · rw [viaEmbedding_apply_of_notMem _ _ _ hx, viaEmbedding_apply_of_notMem]
      rintro ⟨y,hy⟩
      exact hx ⟨y, f.injective hy⟩
  · rw [viaEmbedding_apply_of_notMem _ f _ hz, viaEmbedding_apply_of_notMem]
    rintro ⟨y,hy⟩
    exact hz ⟨e y,hy⟩

private lemma viaEmbedding_swap {n d : ℕ} (e : Fin n ↪ Fin d) (a b : Fin n) :
    (swap a b).viaEmbedding e = swap (e a) (e b) := by
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    exact (viaEmbedding_apply _ _ _).trans (e.injective.map_swap _ _ _)
  · rw [viaEmbedding_apply_of_notMem _ _ _ hi, swap_apply_of_ne_of_ne]
    · exact fun h => hi ⟨a,h.symm⟩
    · exact fun h => hi ⟨b,h.symm⟩

private lemma viaEmbedding_starWord {n d : ℕ} (e : Fin n ↪ Fin d) (a : Fin n) (w : List (Fin n)) :
    (starWord a w).viaEmbedding e = starWord (e a) (w.map e) := by
  change viaEmbeddingHom e (starWord a w) = _
  induction w with
  | nil => simp [starWord]
  | cons b w ih =>
    rw [starWord_cons, map_mul, ih, List.map_cons, starWord_cons, viaEmbeddingHom_apply, viaEmbedding_swap]

private lemma fullCycle_viaEmbedding {n d : ℕ} (e : Fin n ↪ Fin d) (p : G n) :
    fullCycle (p.viaEmbedding e) = fullCycle p + Multiset.replicate (d-n) 1 := by
  have hnd : n ≤ d := by simpa using Fintype.card_le_of_embedding e
  have hs : p.support.card ≤ n := by simpa using Finset.card_le_univ p.support
  simp only [viaEmbedding, fullCycle, cycleType_extendDomain, card_support_extend_domain, add_assoc,
    ← Multiset.replicate_add]
  congr 2
  omega

private lemma extendSucc_viaEmbedding (n : ℕ) : extendSucc n = viaEmbeddingHom (Fin.succEmb n) := by
  ext p i : 2
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (viaFintypeEmbedding_apply_notMem_range p _ (succ_zero_notin n)).trans
      (viaEmbedding_apply_of_notMem p _ _ (succ_zero_notin n)).symm
  · exact (viaFintypeEmbedding_apply_image p _ j).trans (viaEmbedding_apply p (Fin.succEmb n) j).symm

private lemma traceOn_extendA {n : ℕ} (L : YoungDiagram) (e : Fin (n+1) ↪ Fin L.card) (w : A n) :
    traceOn L e (extendA n w) = traceOn L ((Fin.succEmb n).trans e) w := by
  change evaluateCharacter L ((MonoidAlgebra.mapDomainRingHom ℚ (viaEmbeddingHom e)).comp (extendA n) w) =
    evaluateCharacter L (MonoidAlgebra.mapDomainRingHom ℚ _ w)
  simp [extendA, extendSucc_viaEmbedding, viaEmbeddingHom_comp, MonoidAlgebra.mapDomainRingHom_comp]

private def extendPointed {n s : ℕ} (e : Fin s ↪ Fin n) : Fin (s+1) ↪ Fin (n+1) where
  toFun := Fin.cases 0 (fun i => (e i).succ)
  inj' := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b <;> intro h
    · rfl
    · exact False.elim ((Fin.succ_ne_zero (e j)) h.symm)
    · exact False.elim ((Fin.succ_ne_zero (e i)) h)
    · exact congrArg Fin.succ (e.injective (Fin.succ_injective _ h))

private def labelsIn {n : ℕ} (S : Finset (Fin n)) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

private def markEmbedding {n : ℕ} (S : Finset (Fin n)) : Fin S.card ↪ Fin n :=
  (labelsIn S).toEmbedding.trans (Function.Embedding.subtype _)

private def wordSet {n m : ℕ} (f : Fin m → Fin n) : Finset (Fin n) := Finset.univ.image f

private def wordOnMarked {n m : ℕ} (S : Finset (Fin n)) :
    {f : Fin m → Fin n // wordSet f = S} ≃ SurjWords S.card m := by
  have hw (f : Fin m → Fin n) (h : wordSet f = S) (j : Fin m) : f j ∈ S :=
    h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)
  refine ⟨fun ⟨f,h⟩ => ⟨fun j => (labelsIn S).symm ⟨f j, hw f h j⟩, ?_⟩,
    fun ⟨w,h⟩ => ⟨markEmbedding S ∘ w, ?_⟩, ?_, ?_⟩
  · intro i
    have hm : (labelsIn S i).val ∈ wordSet f := h.symm ▸ (labelsIn S i).prop
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hm
    refine ⟨j, (labelsIn S).injective ?_⟩
    rw [(labelsIn S).apply_symm_apply]
    exact Subtype.ext hj
  · ext x
    change x ∈ wordSet (markEmbedding S ∘ w) ↔ x ∈ S
    rw [wordSet, Finset.mem_image]
    simp only [Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨j,rfl⟩
      exact (labelsIn S (w j)).prop
    · intro hx
      obtain ⟨j, hj⟩ := h ((labelsIn S).symm ⟨x,hx⟩)
      exact ⟨j, by rw [hj]; exact congrArg Subtype.val ((labelsIn S).apply_symm_apply _)⟩
  · intro x
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((labelsIn S).apply_symm_apply _)
  · intro x
    apply Subtype.ext
    funext i
    exact (labelsIn S).symm_apply_apply (x.val i)

private lemma word_on_marked_permutation {n m : ℕ} (S : Finset (Fin n))
    (a : SurjWords S.card m) :
    starWord 0 (pointedWord ((wordOnMarked S).symm a).val) =
      (starWord 0 (pointedWord a.val)).viaEmbedding (extendPointed (markEmbedding S)) := by
  rw [viaEmbedding_starWord]
  congr 1
  unfold pointedWord
  rw [List.map_ofFn]
  rfl

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private def characterSumOfSize (L : YoungDiagram) (m s : ℕ) : ℝ :=
  ∑ w : SurjWords s m,
    classCharacter L (fullCycle (starWord 0 (pointedWord w.val)) + Multiset.replicate (L.card-(s+1)) 1)

private lemma characterSumOfSize_vanish (L : YoungDiagram) {m s : ℕ} (h : m < s) :
    characterSumOfSize L m s = 0 := by
  haveI : IsEmpty (SurjWords s m) := ⟨fun ⟨f,hf⟩ =>
    (not_le_of_gt h) (by simpa using Fintype.card_le_of_surjective f hf)⟩
  simp [characterSumOfSize]

private lemma traceOn_firstPower (L : YoungDiagram) {n : ℕ} (e : Fin (n+1) ↪ Fin L.card) (m : ℕ) :
    traceOn L e (firstJucys n ^ m) =
      ∑ s ∈ Finset.range (m+1), (n.choose s : ℝ) * characterSumOfSize L m s := by
  classical
  rw [firstJucys_pow_word, map_sum, ← Equiv.sum_comp (Equiv.sigmaFiberEquiv (wordSet (n := n) (m := m))),
    Fintype.sum_sigma]
  have ht (S : Finset (Fin n)) :
      (∑ f : {f : Fin m → Fin n // wordSet f = S}, traceOn L e (basis (n+1) (starWord 0 (pointedWord f.val)))) =
        characterSumOfSize L m S.card := by
    rw [← Equiv.sum_comp (wordOnMarked S).symm]
    unfold characterSumOfSize
    apply Finset.sum_congr rfl
    intro a _
    rw [traceOn_basis, real_character_in_class, word_on_marked_permutation]
    have hc := congrArg (fun h : G (S.card+1) →* G L.card => h (starWord 0 (pointedWord a.val)))
      (viaEmbeddingHom_comp (extendPointed (markEmbedding S)) e)
    simp only [MonoidHom.comp_apply, viaEmbeddingHom_apply] at hc
    rw [← hc, fullCycle_viaEmbedding]
  change ∑ S : Finset (Fin n), ∑ f : {f : Fin m → Fin n // wordSet f = S},
    traceOn L e (basis (n+1) (starWord 0 (pointedWord f.val))) = _
  simp_rw [ht]
  let T : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card ≤ m)
  have hsub : T ⊆ Finset.univ := Finset.filter_subset _ _
  have hz : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), S ∉ T → characterSumOfSize L m S.card = 0 := by
    intro S _ hS
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hS
    exact characterSumOfSize_vanish L hS
  rw [← Finset.sum_subset hsub hz]
  have hm : ∀ S ∈ T, S.card ∈ Finset.range (m+1) := by
    intro S hS
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2)
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun S => characterSumOfSize L m S.card)]
  apply Finset.sum_congr rfl
  intro s hs
  have har : {x ∈ T | x.card = s} = (Finset.univ : Finset (Fin n)).powersetCard s := by
    have hsm : s ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    ext S
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ hsm, h⟩⟩
  rw [show (∑ x ∈ {x ∈ T | x.card = s}, characterSumOfSize L m x.card) =
      ∑ _x ∈ {x ∈ T | x.card = s}, characterSumOfSize L m s by
    exact Finset.sum_congr rfl (fun S hS => congrArg (characterSumOfSize L m) (Finset.mem_filter.mp hS).2)]
  simp [har, Finset.card_powersetCard, nsmul_eq_mul]

private lemma traceOn_jucysPowers (L : YoungDiagram) (n m : ℕ) (e : Fin n ↪ Fin L.card) :
    traceOn L e (jucysPowers n m) =
      ∑ s ∈ Finset.range (m+1), (n.choose (s+1) : ℝ) * characterSumOfSize L m s := by
  induction n with
  | zero => simp [jucysPowers, Nat.choose_zero_succ]
  | succ n ih =>
    rw [jucysPowers, map_add, traceOn_extendA, ih, traceOn_firstPower, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]

private lemma traceOn_id (L : YoungDiagram) (z : A L.card) :
    traceOn L (Function.Embedding.refl _) z = evaluateCharacter L z := by
  induction z using MonoidAlgebra.induction_on with
  | of p =>
    rw [traceOn_basis, evaluateCharacter_basis]
    congr 1
    apply Equiv.ext
    intro i
    exact viaEmbedding_apply p (Function.Embedding.refl _) i
  | add a b ha hb => simp [ha, hb]
  | smul r a ha =>
    have hf : traceOn L (Function.Embedding.refl _) (r • a) = r • traceOn L (Function.Embedding.refl _) a := by
      change evaluateCharacter L (MonoidAlgebra.mapDomainRingHom ℚ (viaEmbeddingHom _) (r • a)) = _
      rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_smul, ← MonoidAlgebra.mapDomainRingHom_apply,
        map_smul]
      rfl
    rw [hf, ha, map_smul]

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private lemma rowLens_total (mu : YoungDiagram) : (mu.rowLens : Multiset ℕ).sum = mu.card := by
  let f : ℕ × ℕ → ℕ := Prod.fst
  have hmem (c : ℕ × ℕ) (hc : c ∈ mu.cells) : f c ∈ Finset.range (mu.colLen 0) := by
    exact Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp (mu.up_left_mem le_rfl (Nat.zero_le _) hc))
  have h := Finset.card_eq_sum_card_fiberwise hmem
  change mu.rowLens.sum = mu.cells.card
  rw [h, YoungDiagram.rowLens]
  have hr (N : ℕ) : ((List.range N).map mu.rowLen).sum = ∑ i ∈ Finset.range N, mu.rowLen i := by
    induction N with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
  rw [hr]
  apply Finset.sum_congr rfl
  intro x _
  rw [YoungDiagram.rowLen_eq_card]
  rfl

private lemma col_le_card (L : YoungDiagram) : L.colLen 0 ≤ L.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private lemma diagramOfCycles_card {n : ℕ} (p : G n) : (diagramOfCycles p).card = n := by
  rw [← rowLens_total, diagramOfCycles_rows, fullCycle_sum]

private lemma diagramOfCycles_character {s : ℕ} (p : G (s+1)) (L : YoungDiagram) :
    (L.card.choose (s+1) : ℝ) *
      classCharacter L (fullCycle p + Multiset.replicate (L.card-(s+1)) 1) =
      ((s+1).factorial : ℝ)⁻¹ * sharp (diagramOfCycles p) L * dim L := by
  unfold sharp sharpParts
  rw [diagramOfCycles_rows, fullCycle_sum]
  by_cases h : s+1 ≤ L.card
  · rw [if_pos h, falling, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hf : ((s+1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hf, (dim_pos L).ne']
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero, zero_mul]

private def observableMap (L : YoungDiagram) : (YoungDiagram →₀ ℚ) →ₗ[ℚ] ℝ :=
  Finsupp.linearCombination ℚ (fun mu => sharp mu L)

private lemma observableMap_apply (L : YoungDiagram) (a : YoungDiagram →₀ ℚ) :
    observableMap L a = observable a L := by
  simp [observableMap, Finsupp.linearCombination_apply, observable, Rat.smul_def]

private def powerCoeffs (m : ℕ) : YoungDiagram →₀ ℚ :=
  ∑ s ∈ Finset.range (m+1), ∑ w : SurjWords s m,
    Finsupp.single (diagramOfCycles (starWord 0 (pointedWord w.val))) ((s+1).factorial : ℚ)⁻¹

private lemma choose_sum_of_sharp (L : YoungDiagram) (m s : ℕ) :
    (L.card.choose (s+1) : ℝ) * characterSumOfSize L m s =
      (∑ w : SurjWords s m,
        ((s+1).factorial : ℝ)⁻¹ * sharp (diagramOfCycles (starWord 0 (pointedWord w.val))) L) * dim L := by
  rw [characterSumOfSize, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun w _ => diagramOfCycles_character _ _)

private lemma powSum_eq_observable (m : ℕ) (L : YoungDiagram) :
    (∑ c ∈ L.cells, (content c : ℝ)^m) = observable (powerCoeffs m) L := by
  have h := traceOn_jucysPowers L L.card m (Function.Embedding.refl _)
  rw [traceOn_id, jucysPowers_character, character_one_eq_dim] at h
  simp_rw [choose_sum_of_sharp] at h
  rw [← Finset.sum_mul] at h
  apply mul_right_cancel₀ (dim_pos L).ne'
  rw [h, ← observableMap_apply L, powerCoeffs, map_sum]
  simp [observableMap, Finsupp.linearCombination_single, Rat.smul_def]

private def pointedWordsEquiv (s m : ℕ) : SurjWords s m ≃ StarLists s m := by
  classical
  have hw (w : SurjWords s m) : (pointedWord w.val).length = m ∧
      ∀ a : Fin (s+1), a ∈ pointedWord w.val ↔ a ≠ 0 := by
    refine ⟨List.length_ofFn, ?_⟩
    intro a
    rw [pointedWord, List.mem_ofFn]
    constructor
    · rintro ⟨i,rfl⟩
      exact Fin.succ_ne_zero _
    · intro h
      let a' := (nonzeroLabels s).symm ⟨a,h⟩
      obtain ⟨i, hi⟩ := w.prop a'
      exact ⟨i, by rw [hi]; exact congrArg Subtype.val ((nonzeroLabels s).apply_symm_apply _)⟩
  apply Equiv.ofBijective (fun w => ⟨pointedWord w.val, hw w⟩)
  constructor
  · intro a b h
    apply Subtype.ext
    have he := List.ofFn_injective (congrArg Subtype.val h)
    funext i
    exact Fin.succ_injective _ (congrFun he i)
  · intro w
    let get (i : Fin m) := w.val.get (Fin.cast w.prop.1.symm i)
    have hget (i : Fin m) : get i ≠ 0 := (w.prop.2 _).mp (List.get_mem _ _)
    let g (i : Fin m) : Fin s := (nonzeroLabels s).symm ⟨get i,hget i⟩
    have hg (i : Fin m) : (g i).succ = get i :=
      congrArg Subtype.val ((nonzeroLabels s).apply_symm_apply ⟨get i,hget i⟩)
    have he : pointedWord g = w.val := by
      apply List.ext_getElem
      · simpa [pointedWord] using w.prop.1.symm
      · intro i _ _
        simp only [pointedWord, List.getElem_ofFn]
        exact hg _
    have hsurj : Function.Surjective g := by
      intro i
      have hi : i.succ ∈ pointedWord g := he ▸ (w.prop.2 _).mpr (Fin.succ_ne_zero i)
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hi
      exact ⟨j, Fin.succ_injective _ hj⟩
    exact ⟨⟨g,hsurj⟩, Subtype.ext he⟩

private lemma pointedWord_weight {s m : ℕ} (w : SurjWords s m) :
    observableWeight (diagramOfCycles (starWord 0 (pointedWord w.val))) ≤ m+2 := by
  let W := pointedWordsEquiv s m w
  have hf : fixesFresh (0 : Fin (s+1)) ∅ (1 : G (s+1)) := by simp [fixesFresh]
  have h0 : (0 : Fin (s+1)) ∉ W.val := by simp [W.prop.2]
  have hl : (newLabels ∅ W.val).length = s := labelOrder_length (starLabels W)
  have hs := cycle_count_starWord_bound (0 : Fin (s+1)) W.val h0 ∅ 1 hf
  change (fullCycle (1 * starWord 0 W.val)).card + _ ≤ _ at hs
  have hident : (fullCycle (1 : G (s+1))).card = s+1 := by simp [fullCycle]
  rw [one_mul, hident, hl, W.prop.1] at hs
  rw [observableWeight, diagramOfCycles_card, diagramOfCycles_length]
  change s+1+(fullCycle (starWord 0 W.val)).card ≤ _
  omega

private lemma powerCoeffs_vanish_of_weight {m : ℕ} {mu : YoungDiagram} (h : m+2 < observableWeight mu) :
    powerCoeffs m mu = 0 := by
  classical
  simp only [powerCoeffs, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s _
  apply Finset.sum_eq_zero
  intro w _
  have hne : diagramOfCycles (starWord 0 (pointedWord w.val)) ≠ mu := fun he =>
    (not_le_of_gt h) (he ▸ pointedWord_weight w)
  simp [Finsupp.single_apply, hne, Ne.symm hne]

end ShiftedPowerExpansion

namespace ShiftedPowerExpansion
open Equiv Equiv.Perm MarkedStarWords
attribute [local instance] Classical.propDecidable

private lemma diagrams_mem_iff (d n : ℕ) (L : YoungDiagram) :
    L ∈ diagrams d n ↔ L.card = n ∧ L.colLen 0 ≤ d := by
  unfold diagrams
  constructor
  · intro h
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp h
    exact Y.property
  · intro h
    exact Finset.mem_image.mpr ⟨⟨L, h⟩, Finset.mem_univ _, rfl⟩

private lemma diagramsLE_mem_iff (D : ℕ) (L : YoungDiagram) :
    L ∈ diagramsLE D ↔ L.card ≤ D := by
  unfold diagramsLE
  simp only [Finset.mem_biUnion, Finset.mem_range, diagrams_mem_iff]
  constructor
  · rintro ⟨s, hs, he, _⟩
    omega
  · intro h
    exact ⟨L.card, by omega, rfl, (col_le_card L).trans h⟩

private lemma rowLens_injective_multiset {L K : YoungDiagram} (h : (L.rowLens : Multiset ℕ) = K.rowLens) :
    L = K := by
  have hp := Quotient.exact h
  have he := List.Perm.eq_of_pairwise' L.rowLens_sorted.pairwise K.rowLens_sorted.pairwise hp
  rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := L),
      ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := K)]
  simp only [he]

private lemma col_pos_of_card_pos {mu : YoungDiagram} (h : 0 < mu.card) : 0 < mu.colLen 0 := by
  by_contra! hn
  have he : mu.rowLens.length = 0 := by rw [YoungDiagram.length_rowLens]; omega
  have ht := rowLens_total mu
  simp [List.length_eq_zero_iff.mp he] at ht
  omega

private lemma cycleMultiplicity_rows (mu : YoungDiagram) :
    cycleMultiplicity (mu.rowLens : Multiset ℕ) = multiplicityFact mu := by
  unfold cycleMultiplicity multiplicityFact
  simp only [Multiset.coe_count]
  apply Finset.prod_subset
  · intro x hx
    have hxm : x ∈ (mu.rowLens : Multiset ℕ) := Multiset.mem_toFinset.mp hx
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp (Multiset.singleton_le.mpr hxm)
    have he := congrArg Multiset.sum ht
    rw [rowLens_total, Multiset.sum_add, Multiset.sum_singleton] at he
    exact Finset.mem_range.mpr (by omega)
  · intro x hx hnx
    have he : x ∉ (mu.rowLens : Multiset ℕ) := fun h => hnx (Multiset.mem_toFinset.mpr h)
    rw [← Multiset.coe_count, Multiset.count_eq_zero_of_notMem he, Nat.factorial_zero]

private lemma powerCoeffs_top (m : ℕ) (mu : YoungDiagram) (hwt : observableWeight mu = m+2) :
    powerCoeffs m mu = (m.factorial : ℚ) / ((mu.card.factorial : ℚ) * multiplicityFact mu) := by
  classical
  have hcard : 0 < mu.card := by have := col_le_card mu; unfold observableWeight at hwt; omega
  have hcol := col_pos_of_card_pos hcard
  let s := mu.card-1
  have hs : s+1 = mu.card := by dsimp [s]; omega
  have hsm : s ∈ Finset.range (m+1) := by
    unfold observableWeight at hwt
    exact Finset.mem_range.mpr (by dsimp [s]; omega)
  let t : Multiset ℕ := mu.rowLens
  have hcnt : s+1+t.card = m+2 := by
    rw [hs]
    change mu.card + mu.rowLens.length = m+2
    exact YoungDiagram.length_rowLens ▸ hwt
  have hsum : t.sum = s+1 := (rowLens_total mu).trans hs.symm
  have hpos : ∀ a ∈ t, 0 < a := mu.pos_of_mem_rowLens
  have hcount := minimalLists_card s m t hcnt hsum hpos
  let isType (w : SurjWords s m) : Prop := fullCycle (starWord 0 (pointedWord w.val)) = t
  let S : Finset (SurjWords s m) := (Finset.univ : Finset (SurjWords s m)).filter isType
  let e : {w : SurjWords s m // isType w} ≃ MinimalLists s m t :=
    Equiv.subtypeEquiv (pointedWordsEquiv s m) (fun w => Iff.rfl)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    cycleMultiplicity_rows] at hcount
  change S.card * multiplicityFact mu = m.factorial at hcount
  simp only [powerCoeffs, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single s]
  · have hd (w : SurjWords s m) : diagramOfCycles (starWord 0 (pointedWord w.val)) = mu ↔ isType w := by
      change _ ↔ fullCycle (starWord 0 (pointedWord w.val)) = t
      rw [← diagramOfCycles_rows]
      exact ⟨fun he => by rw [he], fun he => rowLens_injective_multiset he⟩
    simp_rw [Finsupp.single_apply, hd]
    rw [← Finset.sum_filter]
    change (∑ _w ∈ S, ((s+1).factorial : ℚ)⁻¹) = _
    rw [Finset.sum_const, nsmul_eq_mul, hs]
    have hc : (S.card : ℚ) * (multiplicityFact mu : ℚ) = ↑m.factorial := by exact_mod_cast hcount
    rw [← hc]
    have hmf : (multiplicityFact mu : ℚ) ≠ 0 := by
      have hpos : 0 < multiplicityFact mu := Finset.prod_pos (fun _ _ => Nat.factorial_pos _)
      exact_mod_cast hpos.ne'
    field_simp [hmf]
  · intro j hj hjne
    apply Finset.sum_eq_zero
    intro a _
    have hne : diagramOfCycles (starWord 0 (pointedWord a.val)) ≠ mu := by
      intro he
      have hc := congrArg YoungDiagram.card he
      rw [diagramOfCycles_card, ← hs] at hc
      omega
    simp [Finsupp.single_apply, hne, Ne.symm hne]
  · exact fun h => (h hsm).elim

private def diffCoeff (k j : ℕ) : ℚ :=
  k.choose j * ((1/2 : ℚ)^(k-j) - (-(1/2) : ℚ)^(k-j))

private lemma shifted_binomial (k : ℕ) (x : ℝ) :
    (x + 1/2)^k - (x - 1/2)^k = ∑ j ∈ Finset.range k, (diffCoeff k j : ℝ) * x^j := by
  rw [sub_eq_add_neg x, add_pow, add_pow, ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one, sub_self, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  simp only [diffCoeff, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_div,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_natCast]
  ring

private lemma diffCoeff_top (k : ℕ) (hk : 0 < k) : diffCoeff k (k-1) = k := by
  rw [diffCoeff, show k-(k-1) = 1 by omega, Nat.choose_symm (show 1 ≤ k by omega), Nat.choose_one_right]
  ring

private def starCoeffs (k : ℕ) : YoungDiagram →₀ ℚ :=
  ∑ j ∈ Finset.range k, diffCoeff k j • powerCoeffs j

private lemma starPower_eq_observable (k : ℕ) (L : YoungDiagram) :
    starPower k L = observable (starCoeffs k) L := by
  rw [starPower_sum_cells]
  simp_rw [shifted_binomial]
  rw [Finset.sum_comm, ← observableMap_apply L, starCoeffs, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, observableMap_apply, ← powSum_eq_observable, Rat.smul_def, Finset.mul_sum]

private lemma starCoeffs_vanish_of_weight (k : ℕ) (mu : YoungDiagram) (h : k+1 < observableWeight mu) :
    starCoeffs k mu = 0 := by
  simp only [starCoeffs, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [Finsupp.smul_apply, powerCoeffs_vanish_of_weight (by omega), smul_zero]

private lemma starCoeffs_top (k : ℕ) (hk : 0 < k) (mu : YoungDiagram) (h : observableWeight mu = k+1) :
    starCoeffs k mu = ((k.descFactorial (mu.colLen 0 - 1) : ℕ) : ℚ) / multiplicityFact mu := by
  have hcard : 0 < mu.card := by have := col_le_card mu; unfold observableWeight at h; omega
  have hcol := col_pos_of_card_pos hcard
  have he : k-(mu.colLen 0-1) = mu.card := by unfold observableWeight at h; omega
  have hk' : (k-1)+2 = k+1 := by omega
  simp only [starCoeffs, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single (k-1)]
  · rw [Finsupp.smul_apply, diffCoeff_top k hk, powerCoeffs_top (k-1) mu (h.trans hk'.symm)]
    have hm : (k : ℚ) * ((k-1).factorial : ℚ) = (k.factorial : ℚ) := by
      have hh := Nat.factorial_succ (k-1)
      rw [show k-1+1 = k by omega] at hh
      exact_mod_cast hh.symm
    have hf : (mu.card.factorial : ℚ) * (k.descFactorial (mu.colLen 0-1) : ℚ) = (k.factorial : ℚ) := by
      have hh := Nat.factorial_mul_descFactorial (show mu.colLen 0-1 ≤ k by unfold observableWeight at h; omega)
      rw [he] at hh
      exact_mod_cast hh
    change (k : ℚ) * _ = _
    rw [← mul_div_assoc, hm, ← hf]
    have hn : (mu.card.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hn]
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    rw [Finsupp.smul_apply, powerCoeffs_vanish_of_weight (by omega), smul_zero]
  · intro hn
    exact (hn (Finset.mem_range.mpr (by omega))).elim

private def leadCoeffs (k : ℕ) : YoungDiagram →₀ ℚ :=
  ∑ mu ∈ (diagramsLE (k+1)).filter (fun mu => observableWeight mu = k+1),
    Finsupp.single mu ((k.descFactorial (mu.colLen 0-1) : ℚ) / multiplicityFact mu)

private lemma leadCoeffs_apply (k : ℕ) (mu : YoungDiagram) :
    leadCoeffs k mu = if observableWeight mu = k+1 then
      (k.descFactorial (mu.colLen 0-1) : ℚ) / multiplicityFact mu else 0 := by
  classical
  let T := (diagramsLE (k+1)).filter (fun mu => observableWeight mu = k+1)
  simp only [leadCoeffs, Finsupp.finsetSum_apply]
  by_cases h : observableWeight mu = k+1
  · have hc : mu.card ≤ k+1 := by unfold observableWeight at h; omega
    have hm : mu ∈ T := Finset.mem_filter.mpr ⟨(diagramsLE_mem_iff _ _).mpr hc,h⟩
    rw [if_pos h, Finset.sum_eq_single_of_mem mu hm]
    · simp
    · intro nu _ hn
      simp [Ne.symm hn]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro nu hn
    have hne : nu ≠ mu := fun he => h (he ▸ (Finset.mem_filter.mp hn).2)
    simp [Ne.symm hne]

private lemma leadCoeffs_observable (k : ℕ) (L : YoungDiagram) :
    observable (leadCoeffs k) L = leading k L := by
  rw [← observableMap_apply, leadCoeffs, map_sum, leading]
  apply Finset.sum_congr rfl
  intro mu _
  simp [observableMap, Finsupp.linearCombination_single, Rat.smul_def, falling]

private def lowerCoeffs (k : ℕ) : YoungDiagram →₀ ℚ :=
  (starCoeffs k).filter (fun mu => observableWeight mu ≤ k)

private lemma starCoeffs_split (k : ℕ) (hk : 0 < k) : starCoeffs k = leadCoeffs k + lowerCoeffs k := by
  ext mu
  rw [Finsupp.add_apply, leadCoeffs_apply, lowerCoeffs, Finsupp.filter_apply]
  by_cases ht : observableWeight mu = k+1
  · have hlt : ¬ observableWeight mu ≤ k := by omega
    rw [if_pos ht, if_neg hlt, add_zero, starCoeffs_top k hk mu ht]
  · rw [if_neg ht, zero_add]
    by_cases hl : observableWeight mu ≤ k
    · rw [if_pos hl]
    · rw [if_neg hl, starCoeffs_vanish_of_weight _ _ (by omega)]

end ShiftedPowerExpansion

open ShiftedPowerExpansion in
theorem solution (k : ℕ) (hk : 0 < k) :
    ∃ a : YoungDiagram →₀ ℚ,
      (∀ mu ∈ a.support, observableWeight mu ≤ k) ∧
      ∀ lambda : YoungDiagram,
        starPower k lambda = leading k lambda + observable a lambda ∧
        remainder k lambda = observable a lambda := by
  refine ⟨lowerCoeffs k, ?_, ?_⟩
  · intro mu hm
    have hf : mu ∈ (starCoeffs k).support.filter (fun x => observableWeight x ≤ k) := by
      simpa only [lowerCoeffs, Finsupp.support_filter] using hm
    exact (Finset.mem_filter.mp hf).2
  · intro L
    have h := starPower_eq_observable k L
    rw [starCoeffs_split k hk, ← observableMap_apply, map_add, observableMap_apply, observableMap_apply,
      leadCoeffs_observable] at h
    exact ⟨h, by rw [remainder, h, add_sub_cancel_left]⟩
