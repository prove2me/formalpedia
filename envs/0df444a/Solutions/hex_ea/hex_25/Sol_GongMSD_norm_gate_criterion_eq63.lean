-- Prove2me | solution 1 for GongMSD.norm_gate_criterion_eq63
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T23:09:46.204619+00:00
-- url     : https://prove2.me/submissions/998184da-36a7-4967-bfe2-c0db46aa266f

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
set_option autoImplicit false

open Matrix
namespace GongMSD

theorem e63_card (s : ℕ) (hs : 1 ≤ s) : Fintype.card (BinField s) = 2 ^ s := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 s (by omega)

theorem e63_pow (s : ℕ) (hs : 1 ≤ s) (x : BinField s) :
    x ^ (2 ^ s - 1) = if x = 0 then 0 else 1 := by
  split_ifs with h
  · subst h
    have := Nat.one_lt_two_pow (show s ≠ 0 by omega)
    exact zero_pow (by omega)
  · have := FiniteField.pow_card_sub_one_eq_one x h
    rwa [e63_card s hs] at this

theorem e63_geom (s : ℕ) : ∑ j : Fin s, 2 ^ j.val = 2 ^ s - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) s, Nat.geomSum_eq le_rfl]; simp

theorem e63_norm_prod (s : ℕ) (x : BinField s) : ∏ j : Fin s, x ^ (2 ^ j.val) = x ^ (2 ^ s - 1) := by
  rw [Finset.prod_pow_eq_pow_sum, e63_geom]

theorem e63_frob (s : ℕ) {ι : Type*} {m : ℕ} (z : Fin m → BinField s) (G : Fin m → ι → BinField s)
    (i : ι) (j : ℕ) :
    (∑ a, z a • G a) i ^ (2 ^ j) = ∑ a, z a ^ (2 ^ j) * G a i ^ (2 ^ j) := by
  rw [Finset.sum_apply, sum_pow_char_pow 2 j]
  simp [smul_eq_mul, mul_pow]


theorem e63_const_sum (s : ℕ) (hs : 1 ≤ s) {m : ℕ} (k : ℕ) (f : (Fin s → Fin m) → BinField s) :
    ∑ α : Fin s → Fin m, f α * (if (∀ j j', α j = α j') ∧ (∀ j, (α j).val < k) then 1 else 0) =
      ∑ c : Fin m, if c.val < k then f (fun _ => c) else 0 := by
  let j0 : Fin s := ⟨0, by omega⟩
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hinj : Function.Injective (fun c : Fin m => fun _ : Fin s => c) := by
    intro c c' h; exact congrFun h j0
  have hfil : (Finset.univ.filter fun α : Fin s → Fin m =>
      (∀ j j', α j = α j') ∧ (∀ j, (α j).val < k)) =
      (Finset.univ.filter fun c : Fin m => c.val < k).map ⟨_, hinj⟩ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨α j0, h2 j0, funext fun j => h1 j0 j⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨fun _ _ => rfl, fun _ => hc⟩
  rw [hfil, Finset.sum_map]
  rfl

theorem e63_key (s : ℕ) (hs : 1 ≤ s) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (h63 : TwistedSOrth s G k) (z : Fin m → BinField s) :
    ∑ i, (∑ a, z a • G a) i ^ (2 ^ s - 1) =
      ∑ a : Fin m, if a.val < k then z a ^ (2 ^ s - 1) else 0 := by
  have step1 : ∀ i, (∑ a, z a • G a) i ^ (2 ^ s - 1) =
      ∑ α : Fin s → Fin m, ∏ j : Fin s, (z (α j) ^ (2 ^ j.val) * G (α j) i ^ (2 ^ j.val)) := by
    intro i
    rw [← e63_norm_prod]
    simp_rw [e63_frob]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [step1]
  rw [Finset.sum_comm]
  simp_rw [Finset.prod_mul_distrib]
  unfold TwistedSOrth at h63
  simp_rw [← Finset.mul_sum, h63]
  rw [e63_const_sum s hs k]
  simp_rw [e63_norm_prod]

theorem e63_sub_sum {m : ℕ} (k : ℕ) {M : Type*} [AddCommMonoid M] (f : {a : Fin m // k ≤ a.val} → M) :
    ∑ i, f i = ∑ a : Fin m, if h : k ≤ a.val then f ⟨a, h⟩ else 0 := by
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine (Finset.sum_bij (fun i _ => ⟨i.1, by simp [i.2]⟩) (by simp) (by
    intro a _ b _ h
    have := congrArg Subtype.val h
    exact Subtype.ext this)
    (by intro b _; exact ⟨⟨b.1, (Finset.mem_filter.mp b.2).2⟩, by simp, rfl⟩) (by intro a _; rfl))

theorem e63_coset (s : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (G : Fin m → ι → BinField s) (k : ℕ) (u : Fin m → BinField s) (x : ι → BinField s)
    (hx : x - logicalWord G k u ∈ stabSpace G k) :
    ∃ z : Fin m → BinField s, x = ∑ a, z a • G a ∧ ∀ a : Fin m, a.val < k → z a = u a := by
  have hset : {v | ∃ a : Fin m, k ≤ a.val ∧ G a = v} =
      Set.range (fun a : {a : Fin m // k ≤ a.val} => G a.1) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.exists, exists_prop]
  rw [stabSpace, hset, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨fun a => if h : k ≤ a.val then c ⟨a, h⟩ else u a, ?_, ?_⟩
  · have hx' : x = logicalWord G k u + ∑ i, c i • G i.1 := by rw [hc]; abel
    rw [hx', logicalWord, e63_sub_sum k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases h : k ≤ a.val
    · rw [if_neg (by omega), dif_pos h, zero_add]; simp only [dif_pos h]
    · rw [if_pos (by omega), dif_neg h, add_zero]; simp only [dif_neg h]
  · intro a ha
    simp only [dif_neg (show ¬ k ≤ a.val by omega)]

/-- The bit `[x ≠ 0]` as a natural number. -/
noncomputable def e63tb (s : ℕ) (x : BinField s) : ℕ := if x = 0 then 0 else 1

theorem e63_pow_cast (s : ℕ) (hs : 1 ≤ s) (x : BinField s) :
    x ^ (2 ^ s - 1) = ((e63tb s x : ℕ) : BinField s) := by
  rw [e63_pow s hs]; unfold e63tb; split_ifs <;> simp

theorem e63_toBit (s : ℕ) (hs : 1 ≤ s) (x : BinField s) :
    toBit (x ^ (2 ^ s - 1)) = ((e63tb s x : ℕ) : ZMod 2) := by
  rw [e63_pow s hs]; unfold toBit e63tb; split_ifs <;> simp_all

theorem e63_sgn (n : ℕ) : sgn ((n : ℕ) : ZMod 2) = (-1 : ℂ) ^ n := by
  unfold sgn; rw [ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

theorem e63_main (s : ℕ) (hs : 1 ≤ s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (G : Fin m → ι → BinField s) (k : ℕ) (h63 : TwistedSOrth s G k)
    (u : Fin m → BinField s) :
    transversalDiag (fun _ γ => sgn (toBit (γ ^ (2 ^ s - 1)))) *ᵥ codeState G k u =
      sgn (∑ a : Fin m, if a.val < k then toBit (u a ^ (2 ^ s - 1)) else 0) • codeState G k u := by
  funext x
  rw [transversalDiag, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  unfold codeState
  split_ifs with hx
  swap
  · simp
  rw [mul_one, mul_one]
  obtain ⟨z, rfl, hz⟩ := e63_coset s G k u x hx
  have hkey := e63_key s hs G k h63 z
  simp_rw [e63_pow_cast s hs] at hkey
  have hR : (∑ a : Fin m, if a.val < k then ((e63tb s (z a) : ℕ) : BinField s) else 0) =
      (((∑ a : Fin m, if a.val < k then e63tb s (z a) else 0 : ℕ)) : BinField s) := by
    push_cast; rfl
  rw [hR] at hkey
  push_cast at hkey
  have hmod := (CharP.natCast_eq_natCast (BinField s) 2).mp (by exact_mod_cast hkey)
  have hL : ∏ i, sgn (toBit ((∑ a, z a • G a) i ^ (2 ^ s - 1))) =
      (-1 : ℂ) ^ (∑ i, e63tb s ((∑ a, z a • G a) i)) := by
    simp_rw [e63_toBit s hs, e63_sgn]
    rw [Finset.prod_pow_eq_pow_sum]
  have hRs : (∑ a : Fin m, if a.val < k then toBit (u a ^ (2 ^ s - 1)) else 0) =
      (((∑ a : Fin m, if a.val < k then e63tb s (z a) else 0 : ℕ)) : ZMod 2) := by
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with ha
    · rw [← hz a ha, e63_toBit s hs]
    · rfl
  rw [hL, hRs, e63_sgn, neg_one_pow_eq_pow_mod_two, hmod, ← neg_one_pow_eq_pow_mod_two]

end GongMSD

theorem solution (s : ℕ) (hs : 1 ≤ s) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (G : Fin m → ι → GongMSD.BinField s) (k : ℕ) (h63 : GongMSD.TwistedSOrth s G k)
    (u : Fin m → GongMSD.BinField s) :
    GongMSD.transversalDiag (fun _ γ => GongMSD.sgn (GongMSD.toBit (γ ^ (2 ^ s - 1)))) *ᵥ
        GongMSD.codeState G k u =
      GongMSD.sgn (∑ a : Fin m, if a.val < k then GongMSD.toBit (u a ^ (2 ^ s - 1)) else 0) •
        GongMSD.codeState G k u :=
  GongMSD.e63_main s hs G k h63 u
