-- Prove2me | solution 1 for RamanujanNested.deficitS_growth_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:05:00.540353+00:00
-- url     : https://prove2.me/submissions/bdf5225e-4968-4d3c-bed9-2c6448e85369

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
public import Theorems.hex_c3.hex_95.Thm_RamanujanNested_altSum_identity
public import Theorems.hex_d9.hex_c9.Thm_RamanujanNested_altSum_nonneg
public import Theorems.hex_89.hex_85.Thm_RamanujanNested_altSum_shift_ge_one
public import Theorems.hex_bc.hex_ef.Thm_RamanujanNested_limitValNS_ge_one
public import Theorems.hex_f1.hex_f3.Thm_RamanujanNested_limitValNS_functional_eq
public import Theorems.hex_7c.hex_5c.Thm_RamanujanNested_deficitS_nonneg
section
namespace RamanujanNested
open Finset
open Filter Topology
private theorem geomSum_ge_of_ge_one {N x : ℝ} (hN0 : 0 ≤ N) (hx : 1 ≤ x) (n : ℕ) :
    (∑ i ∈ range n, N ^ i) ≤ ∑ i ∈ range n, N ^ i * x ^ (n - 1 - i) := by
  apply Finset.sum_le_sum
  intro i _
  have hxp : (1 : ℝ) ≤ x ^ (n - 1 - i) := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hx (n - 1 - i)
    rwa [one_pow] at h
  have hNi : (0 : ℝ) ≤ N ^ i := by positivity
  calc N ^ i = N ^ i * 1 := (mul_one _).symm
    _ ≤ N ^ i * x ^ (n - 1 - i) := mul_le_mul_of_nonneg_left hxp hNi
private theorem geomFactor_ge_even' {N L : ℝ} (hN2 : 2 ≤ N) (hL1 : 1 ≤ L) (n : ℕ) :
    N ^ n - 1 ≤ (∑ i ∈ range n, N ^ i * L ^ (n - 1 - i)) * (N - 1) := by
  have hNge : (0 : ℝ) ≤ N := by linarith
  have hN1pos : (0 : ℝ) < N - 1 := by linarith
  have hsum_ge := geomSum_ge_of_ge_one hNge hL1 n
  have hgeom : (∑ i ∈ range n, N ^ i) * (N - 1) = N ^ n - 1 := by
    have h := geom_sum₂_mul N (1 : ℝ) n
    simpa using h
  have hmul := mul_le_mul_of_nonneg_right hsum_ge hN1pos.le
  linarith [hmul, hgeom]
private theorem factor_pow_sub (N L : ℝ) (n : ℕ) :
    (∑ i ∈ range n, N ^ i * L ^ (n - 1 - i)) * (N - L) = N ^ n - L ^ n :=
  geom_sum₂_mul N L n
end RamanujanNested
end

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N : ℝ} (hN : 2 ≤ N) :
    deficitS n N * (N + 1) * shrinkFactor n N ≤ deficitS n (N + 1) * (N - 1) := by
  have hNp1pos : (0 : ℝ) < N + 1 := by linarith
  have hL_ge1 := limitValNS_ge_one hn hN
  have hDnn : 0 ≤ deficitS n N := deficitS_nonneg hn hN
  have hsign : (-1 : ℝ) ^ n = -1 := hodd.neg_one_pow
  have hFE := limitValNS_functional_eq hn hN
  rw [hsign] at hFE
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    linarith
  have hkey := altSum_shift_ge_one hn hN
  rw [hsign] at hkey
  have hL1_nonneg : (0 : ℝ) ≤ -1 + altSum n N * limitValNS n (N + 1) := by
    have hL1' := limitValNS_ge_one hn (show 2 ≤ N + 1 by linarith)
    have hanneg : 0 ≤ altSum n N := altSum_nonneg (by linarith : (1 : ℝ) ≤ N)
    nlinarith [hL1', hanneg, hkey]
  have hLn : (limitValNS n N) ^ n = -1 + altSum n N * limitValNS n (N + 1) := by
    have hexp1 : (1 / (n : ℝ)) * (n : ℝ) = 1 := by field_simp
    rw [hFE, ← Real.rpow_natCast _ n, ← Real.rpow_mul hL1_nonneg, hexp1, Real.rpow_one]
  have hNn_eq : N ^ n = -1 + altSum n N * (N + 1) := by
    have hid := altSum_identity n N
    rw [hsign] at hid
    linarith [hid]
  have hsub : N ^ n - (limitValNS n N) ^ n = altSum n N * deficitS n (N + 1) := by
    unfold deficitS
    rw [hLn, hNn_eq]; ring
  have hfact := factor_pow_sub N (limitValNS n N) n
  have hNL : N - limitValNS n N = deficitS n N := rfl
  rw [hNL] at hfact
  have hfact2 : (∑ i ∈ range n, N ^ i * (limitValNS n N) ^ (n - 1 - i)) * deficitS n N =
      altSum n N * deficitS n (N + 1) := by linarith [hfact, hsub]
  have hSge := geomFactor_ge_even' hN hL_ge1 n
  have haltval : altSum n N * (N + 1) = N ^ n + 1 := by
    have hid := altSum_identity n N
    rw [hsign] at hid; linarith [hid]
  have hNnpos : (0 : ℝ) < N ^ n + 1 := by positivity
  have hanpos : 0 < altSum n N := by
    by_contra hcon
    replace hcon := not_lt.mp hcon
    have hle0 : altSum n N * (N + 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcon hNp1pos.le
    linarith [haltval, hNnpos, hle0]
  have hstep2 : (N ^ n - 1) * deficitS n N ≤
      (∑ i ∈ range n, N ^ i * (limitValNS n N) ^ (n - 1 - i)) * (N - 1) * deficitS n N :=
    mul_le_mul_of_nonneg_right hSge hDnn
  have hreassoc : (∑ i ∈ range n, N ^ i * (limitValNS n N) ^ (n - 1 - i)) * (N - 1) *
      deficitS n N = altSum n N * deficitS n (N + 1) * (N - 1) := by
    rw [show (∑ i ∈ range n, N ^ i * (limitValNS n N) ^ (n - 1 - i)) * (N - 1) * deficitS n N =
        ((∑ i ∈ range n, N ^ i * (limitValNS n N) ^ (n - 1 - i)) * deficitS n N) * (N - 1) from
        by ring, hfact2]
  rw [hreassoc] at hstep2
  have hmul2 : (N ^ n - 1) * deficitS n N * (N + 1) ≤
      altSum n N * deficitS n (N + 1) * (N - 1) * (N + 1) :=
    mul_le_mul_of_nonneg_right hstep2 hNp1pos.le
  have hreassoc2 : altSum n N * deficitS n (N + 1) * (N - 1) * (N + 1) =
      (altSum n N * (N + 1)) * deficitS n (N + 1) * (N - 1) := by ring
  rw [hreassoc2, haltval] at hmul2
  have hshrink_eq : shrinkFactor n N = (N ^ n - 1) / (N ^ n + 1) := by
    unfold shrinkFactor
    have hNnpos' : (N ^ n + 1 : ℝ) ≠ 0 := ne_of_gt hNnpos
    field_simp
    ring
  rw [hshrink_eq, show deficitS n N * (N + 1) * ((N ^ n - 1) / (N ^ n + 1)) =
      deficitS n N * (N + 1) * (N ^ n - 1) / (N ^ n + 1) from by ring,
      div_le_iff₀ hNnpos]
  have hgoal_eq : deficitS n N * (N + 1) * (N ^ n - 1) =
      (N ^ n - 1) * deficitS n N * (N + 1) := by ring
  have htarget_eq : deficitS n (N + 1) * (N - 1) * (N ^ n + 1) =
      (N ^ n + 1) * deficitS n (N + 1) * (N - 1) := by ring
  rw [hgoal_eq, htarget_eq]
  exact hmul2
end RamanujanNested
