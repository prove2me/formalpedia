-- Prove2me | solution 1 for ChainMapHierarchy.theorem_C_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:00:44.50071+00:00
-- url     : https://prove2.me/submissions/f18f0cfd-0aa7-4279-ac58-56a93223f901

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_c3a18079

theorem pair_cobd (C : F2Complex) (a b : C.ι → ZMod 2) :
    C.pair (C.cobdMap a) b = C.pair a (C.bdMap b) := by
  unfold BasedComplex.pair BasedComplex.cobdMap BasedComplex.bdMap
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem pair_add_left (C : F2Complex) (a a' b : C.ι → ZMod 2) :
    C.pair (a + a') b = C.pair a b + C.pair a' b := by
  unfold BasedComplex.pair
  simp [add_mul, Finset.sum_add_distrib]

theorem pair_sub_left (C : F2Complex) (a a' b : C.ι → ZMod 2) :
    C.pair (a - a') b = C.pair a b - C.pair a' b := by
  unfold BasedComplex.pair
  simp [sub_mul, Finset.sum_sub_distrib]

theorem pair_sub_right (C : F2Complex) (a b b' : C.ι → ZMod 2) :
    C.pair a (b - b') = C.pair a b - C.pair a b' := by
  unfold BasedComplex.pair
  simp [mul_sub, Finset.sum_sub_distrib]

theorem pair_zero_right (C : F2Complex) (a : C.ι → ZMod 2) : C.pair a 0 = 0 := by
  simp [BasedComplex.pair]

theorem pair_sum_smul_left (C : F2Complex) (s : C.ι → ZMod 2) (v : C.ι → C.ι → ZMod 2)
    (b : C.ι → ZMod 2) :
    C.pair (∑ x, s x • v x) b = ∑ x, s x * C.pair (v x) b := by
  unfold BasedComplex.pair
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem row_eq (C : F2Complex) (y : C.ι) :
    C.cobdMap (C.basisVec y) = ∑ x, C.bd y x • C.basisVec x := by
  funext z
  simp [BasedComplex.cobdMap, BasedComplex.basisVec,
    Finset.sum_apply, Pi.single_apply]

theorem capProd_mem_deg (C : F2Complex) (P : CochainProduct C) (p q : ℤ)
    (b a : C.ι → ZMod 2) :
    capProd P p q b a ∈ C.degSubmodule (p - q) := by
  intro x hx
  simp [capProd, hx]

theorem bd_capProd (C : F2Complex) (hC : C.IsChainComplex) (P : CochainProduct C) (r s : ℤ)
    (c a : C.ι → ZMod 2) (y : C.ι) :
    C.bdMap (capProd P r s c a) y =
      if C.deg y + 1 = r - s then C.pair (P.mul a (C.cobdMap (C.basisVec y))) c else 0 := by
  have hbd : C.bdMap (capProd P r s c a) y = ∑ x, C.bd y x * capProd P r s c a x := by
    simp [BasedComplex.bdMap, Matrix.mulVec, dotProduct]
  rw [hbd, row_eq, map_sum]
  simp only [map_smul]
  rw [pair_sum_smul_left]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hb : C.bd y x = 0
    · simp [hb]
    · have hdeg := hC.1 y x hb
      have hx : C.deg x = r - s := by omega
      simp [capProd, hx]
  · refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hb : C.bd y x = 0
    · simp [hb]
    · have hdeg := hC.1 y x hb
      have hx : C.deg x ≠ r - s := by omega
      simp [capProd, hx]

theorem char2 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide

end P2M_c3a18079

open P2M_c3a18079 in
theorem solution (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (p q : ℤ) :
    (∀ b ∈ C.cycles p, ∀ a ∈ C.cocycles q,
      capProd P.toCochainProduct p q b a ∈ C.cycles (p - q)) ∧
    (∀ b ∈ C.cycles p, ∀ b' ∈ C.cycles p, ∀ a ∈ C.cocycles q, ∀ a' ∈ C.cocycles q,
      b' - b ∈ C.boundaries p → a' - a ∈ C.coboundaries q →
        capProd P.toCochainProduct p q b' a' - capProd P.toCochainProduct p q b a ∈
          C.boundaries (p - q)) := by
  constructor
  · intro b hb a ha
    rw [BasedComplex.cycles, Submodule.mem_inf, LinearMap.mem_ker] at hb ⊢
    rw [BasedComplex.cocycles, Submodule.mem_inf, LinearMap.mem_ker] at ha
    refine ⟨capProd_mem_deg C _ p q b a, ?_⟩
    funext y
    rw [bd_capProd C hC]
    split_ifs
    · have hL := P.leibniz a (C.basisVec y)
      rw [ha.2, map_zero, LinearMap.zero_apply, zero_add] at hL
      rw [← hL, pair_cobd, hb.2, pair_zero_right]
      rfl
    · rfl
  · intro b hb b' hb' a ha a' ha' hbb haa
    rw [BasedComplex.cycles, Submodule.mem_inf, LinearMap.mem_ker] at hb hb'
    rw [BasedComplex.cocycles, Submodule.mem_inf, LinearMap.mem_ker] at ha ha'
    rw [BasedComplex.boundaries, Submodule.mem_inf, LinearMap.mem_range] at hbb
    rw [BasedComplex.coboundaries, Submodule.mem_inf, LinearMap.mem_range] at haa
    have hdecomp : capProd P.toCochainProduct p q b' a' - capProd P.toCochainProduct p q b a =
        capProd P.toCochainProduct p q (b' - b) a' +
          capProd P.toCochainProduct p q b (a' - a) := by
      funext x
      simp only [capProd, Pi.sub_apply, Pi.add_apply]
      split_ifs
      · rw [pair_sub_right, map_sub, LinearMap.sub_apply, pair_sub_left]
        ring
      · simp
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ ?_
    · obtain ⟨-, c, hc⟩ := hbb
      rw [← hc, BasedComplex.boundaries, Submodule.mem_inf, LinearMap.mem_range]
      refine ⟨capProd_mem_deg C _ p q _ a', capProd P.toCochainProduct (p + 1) q c a', ?_⟩
      funext x
      rw [bd_capProd C hC]
      simp only [capProd]
      have hiff : (C.deg x + 1 = p + 1 - q) ↔ (C.deg x = p - q) := by omega
      by_cases h : C.deg x = p - q
      · rw [if_pos (hiff.mpr h), if_pos h]
        rw [← pair_cobd, P.leibniz, ha'.2, map_zero, LinearMap.zero_apply, zero_add]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    · obtain ⟨-, f, hf⟩ := haa
      rw [← hf, BasedComplex.boundaries, Submodule.mem_inf, LinearMap.mem_range]
      refine ⟨capProd_mem_deg C _ p q b _, capProd P.toCochainProduct p (q - 1) b f, ?_⟩
      funext x
      rw [bd_capProd C hC]
      simp only [capProd]
      have hiff : (C.deg x + 1 = p - (q - 1)) ↔ (C.deg x = p - q) := by omega
      by_cases h : C.deg x = p - q
      · rw [if_pos (hiff.mpr h), if_pos h]
        have h0 : C.pair (C.cobdMap (P.mul f (C.basisVec x))) b = 0 := by
          rw [pair_cobd, hb.2, pair_zero_right]
        rw [P.leibniz, pair_add_left] at h0
        exact (char2 _ _ h0).symm
      · rw [if_neg (mt hiff.mp h), if_neg h]

