-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_2_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:21:31.133219+00:00
-- url     : https://prove2.me/submissions/03f0ccda-8168-481a-9210-a3731f395fc1

import Definitions.hex_38.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch1
import Definitions.hex_98.hex_94.Def_RamanujanLostNotebook_PartI_ch02_ch02K
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_48.hex_2b.Def_RNotes_PartI_Chapter02_Entry_2_6_2
import Theorems.hex_9a.hex_81.Thm_RamanujanLostNotebook_PartI_entry_2_6_2_c
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_2_d`

Title: Radical evaluation of the k-parameter.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.18).
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_6_2.part04_of_le` (`(1 - k q)/(1 + k q) = rhs18 (t1 q)` for `0 < q ≤ exp(-π√(2/5))`); printed version refuted by `RNotes.PartI.Chapter02.Entry_2_6_2.not_literalStatement`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: domain/branch. The node covers all `0 < q < 1` using the sign `ch02Branch1 q` (`1` for `q ≤ exp(-π√(2/5))`, `-1` beyond); rnote `Entry_2_6_2.part04_of_le` proves only `0 < q ≤ exp(-π√(2/5))` (where the sign is `1`). For `exp(-π√(2/5)) < q < 1` rnote has no theorem (its `not_literalStatement` only refutes the `+` sign there), so that half of the node is NOT covered by rnote.
Difference: platform `ch02K q = ch02RReal q * ch02RReal (q ^ 2) ^ 2` versus rnote `RNotes.PartI.Chapter02.Entry_2_6_2.k q = R q * R (q ^ 2) ^ 2` (same shape; differs only through the definition of R).
Difference: platform `ch02RReal q` is the real part of `q^(1/5) * rrH q / rrG q`; rnote `RNotes.PartI.Chapter02.R q` is the `limUnder` of the approximants `rrApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of `rrG`/`rrH` with rnote `G`/`H` (unchecked).
Difference: node `t = (ch02T1 (Real.log q)).re`, built from complex `thetaChi` and `Complex.exp (log q / 6)`; rnote `RNotes.PartI.Chapter02.Entry_2_5_1.t1 q = q^(1/6) * chi (-q) / chi (-q ^ 5)` with real `chi x = qPochR (-x) (x ^ 2)`. Needs `Complex.exp (log q / 6) = q^(1/6)` and `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`.
Difference: rnote `rhs18 t = 1 / 4 * X * Y`; the node writes `X * Y / 4` with `a ^ 6`, `b ^ 6` and `ch02Branch1 q * √(b ^ 6 - t ^ 6)` in the second factor.
Difference: extra conjuncts `rrG q ≠ 0`, `rrG (q ^ 2) ≠ 0`, `1 + k ≠ 0`, `thetaChi (-q ^ 5) ≠ 0` and three radicands `≥ 0`.
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02.T1RRAlgebra (sq_unique)
open RNotes.PartI.Chapter02.T1RRRadicals (A B golden_data)

private theorem p262d_lt_of_sq_lt {x y : ℝ} (hy : 0 ≤ y)
    (h : x^2 < y^2) : x < y := by
  by_contra! hn
  exact (not_le_of_gt h) (pow_le_pow_left₀ hy hn 2)

/-- The two signed radical expressions are related by the fractional
linear transformation u ↦ (1-u)/(1+u). -/
private theorem p262d_transfer (T e u : ℝ)
    (ht : 0 < T) (hX : 0 ≤ 1-T*A) (hY : 0 ≤ 1-T*B)
    (he : e = 1 ∨ e = -1)
    (huval : u = (Real.sqrt (1-T)-e*Real.sqrt (1-T*A)) *
      (Real.sqrt (1-T*B)-Real.sqrt (1-T))/(4*T)) :
    1+u ≠ 0 ∧ 0 ≤ A-T ∧ 0 ≤ 1-T ∧ 0 ≤ B-T ∧
      (1-u)/(1+u) = (Real.sqrt (A-T)-Real.sqrt (1-T)) *
        (e*Real.sqrt (B-T)+Real.sqrt (1-T))/4 := by
  obtain ⟨hA, _, hB, hB1, hABs, hABp⟩ := golden_data
  have ht1 : T < 1 := by
    have hp := mul_pos ht (sub_pos.mpr hA)
    nlinarith only [hp, hX]
  have hAT : 0 < A-T := by linarith only [hA, ht1]
  have hBT : 0 ≤ B-T := by
    have hh : B*(1-T*A) = B-T := by linear_combination -T*hABp
    rw [← hh]
    exact mul_nonneg hB.le hX
  let c := Real.sqrt (1-T)
  let x := Real.sqrt (1-T*A)
  let y := Real.sqrt (1-T*B)
  let d := Real.sqrt (A-T)
  let f := Real.sqrt (B-T)
  have hc : 0 < c := Real.sqrt_pos.2 (sub_pos.mpr ht1)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hf : 0 ≤ f := Real.sqrt_nonneg _
  have hc2 : c^2 = 1-T := Real.sq_sqrt (sub_nonneg.mpr ht1.le)
  have hx2 : x^2 = 1-T*A := Real.sq_sqrt hX
  have hy2 : y^2 = 1-T*B := Real.sq_sqrt hY
  have hd2 : d^2 = A-T := Real.sq_sqrt hAT.le
  have hf2 : f^2 = B-T := Real.sq_sqrt hBT
  have hxc : x < c := by
    apply p262d_lt_of_sq_lt hc.le
    rw [hx2, hc2]
    nlinarith only [mul_pos ht (sub_pos.mpr hA)]
  have hcy : c < y := by
    apply p262d_lt_of_sq_lt hy
    rw [hc2, hy2]
    nlinarith only [mul_pos ht (sub_pos.mpr hB1)]
  have hcd : c < d := by
    apply p262d_lt_of_sq_lt hd
    rw [hc2, hd2]
    linarith only [hA]
  have hfc : f < c := by
    apply p262d_lt_of_sq_lt hc.le
    rw [hf2, hc2]
    linarith only [hB1]
  have he2 : e^2 = 1 := by
    rcases he with h | h <;> rw [h] <;> norm_num
  have hex : 0 < c-e*x := by
    rcases he with h | h
    · rw [h, one_mul]
      exact sub_pos.mpr hxc
    · rw [h, neg_one_mul, sub_neg_eq_add]
      exact add_pos_of_pos_of_nonneg hc hx
  have hef : 0 < e*f+c := by
    rcases he with h | h
    · rw [h, one_mul]
      exact add_pos_of_nonneg_of_pos hf hc
    · rw [h, neg_one_mul]
      linarith only [hfc]
  have h16 : (A-1)*(1-B) = 16 := by
    linear_combination hABs-hABp
  have hcX : c^2-(e*x)^2 = (A-1)*T := by
    rw [mul_pow, he2, one_mul, hc2, hx2]
    ring
  have hyC : y^2-c^2 = (1-B)*T := by
    rw [hy2, hc2]
    ring
  have hdC : d^2-c^2 = A-1 := by
    rw [hd2, hc2]
    ring
  have hcF : c^2-(e*f)^2 = 1-B := by
    rw [mul_pow, he2, one_mul, hc2, hf2]
    ring
  have huval' : u = (c-e*x)*(y-c)/(4*T) := huval
  have hu : 0 < u := by
    rw [huval']
    exact div_pos (mul_pos hex (sub_pos.mpr hcy)) (by positivity)
  let v := (d-c)*(e*f+c)/4
  have hv : 0 < v := div_pos (mul_pos (sub_pos.mpr hcd) hef) (by norm_num)
  have huc : 1/u = (c+e*x)*(y+c)/(4*T) := by
    apply (div_eq_iff hu.ne').2
    rw [huval']
    symm
    calc
      _ = (c^2-(e*x)^2)*(y^2-c^2)/(16*T^2) := by
        field_simp [ht.ne'] <;> ring
      _ = ((A-1)*(1-B))*T^2/(16*T^2) := by
        rw [hcX, hyC]
        ring
      _ = 1 := by rw [h16]; field_simp [ht.ne'] <;> ring
  have hvc : 1/v = (d+c)*(c-e*f)/4 := by
    apply (div_eq_iff hv.ne').2
    dsimp only [v]
    symm
    calc
      _ = (d^2-c^2)*(c^2-(e*f)^2)/16 := by ring
      _ = 1 := by rw [hdC, hcF, h16]; norm_num
  have huInv : 1/u-u = (c^2+e*(x*y))/(2*T) := by
    rw [huc, huval']
    field_simp [ht.ne'] <;> ring
  have hvInv : 1/v-v = (c^2-e*(d*f))/2 := by
    rw [hvc]
    dsimp only [v]
    ring
  have hxy_df : x*y = d*f := by
    apply sq_unique (mul_nonneg hx hy) (mul_nonneg hd hf)
    rw [mul_pow, mul_pow, hx2, hy2, hd2, hf2]
    linear_combination (T^2-1)*hABp
  have hdisc : c^4-(x*y)^2 = 16*T := by
    rw [show c^4 = (c^2)^2 by ring, hc2, mul_pow, hx2, hy2]
    linear_combination T*hABs-T^2*hABp
  have hxylt : x*y < c^2 := by
    apply p262d_lt_of_sq_lt (sq_nonneg c)
    nlinarith only [hdisc, ht]
  have hdiff : 0 < 1/u-u := by
    rw [huInv]
    apply div_pos _ (by positivity)
    rcases he with h | h
    · rw [h, one_mul]
      exact add_pos_of_pos_of_nonneg (pow_pos hc 2) (mul_nonneg hx hy)
    · rw [h, neg_one_mul]
      linarith only [hxylt]
  have hu1 : u < 1 := by
    have hh := mul_pos hdiff hu
    have hmul : (1/u-u)*u = 1-u^2 := by
      field_simp [hu.ne'] <;> ring
    rw [hmul] at hh
    apply p262d_lt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith only [hh]
  have hprod : (1/u-u)*(1/v-v) = 4 := by
    rw [huInv, hvInv, ← hxy_df]
    calc
      _ = (c^4-e^2*(x*y)^2)/(4*T) := by
        field_simp [ht.ne'] <;> ring
      _ = 4 := by
        rw [he2, one_mul, hdisc]
        field_simp [ht.ne'] <;> ring
  have hpoly : (1-u^2)*(1-v^2) = 4*u*v := by
    calc
      _ = ((1/u-u)*(1/v-v))*(u*v) := by
        field_simp [hu.ne', hv.ne'] <;> ring
      _ = _ := by rw [hprod]; ring
  have hfactor : (1-u-v-u*v)*(1+u+v-u*v) = 0 := by
    linear_combination hpoly
  have hother : 0 < 1+u+v-u*v := by
    have hh := mul_pos (sub_pos.mpr hu1) hv
    nlinarith only [hh, hu]
  have hlin : 1-u-v-u*v = 0 :=
    (mul_eq_zero.mp hfactor).resolve_right hother.ne'
  have hplus : 1+u ≠ 0 := ne_of_gt (by linarith only [hu])
  refine ⟨hplus, hAT.le, sub_nonneg.mpr ht1.le, hBT, ?_⟩
  change (1-u)/(1+u) = v
  apply (div_eq_iff hplus).2
  nlinarith only [hlin]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02.T1RRAlgebra (sq_unique)
open RNotes.PartI.Chapter02.T1RRRadicals (A B golden_data)
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re;
    let a : ℝ := ((Real.sqrt (5) + 1) / 2);
    let b : ℝ := ((Real.sqrt (5) - 1) / 2);
    (rrG ((q : ℂ))) ≠ 0 ∧
    (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧
    ((1 + ch02K (q))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    0 ≤ (((a ^ 6) - (t ^ 6))) ∧
    0 ≤ ((1 - (t ^ 6))) ∧
    0 ≤ (((b ^ 6) - (t ^ 6))) ∧
    ((1 - ch02K (q)) / (1 + ch02K (q))) =
      (((Real.sqrt (((a ^ 6) - (t ^ 6))) - Real.sqrt ((1 - (t ^ 6)))) * ((ch02Branch1 (q) * Real.sqrt (((b ^ 6) - (t ^ 6)))) + Real.sqrt ((1 - (t ^ 6))))) / 4) := by
  dsimp only
  have hc := entry_2_6_2_c q hq0 hq1
  dsimp only at hc
  obtain ⟨hG, hG2, hchi, hden, _, hX, hY, huval⟩ := hc
  let T : ℝ := ((ch02T1 (((Real.log q : ℝ) : ℂ))).re)^6
  have htne : T ≠ 0 := by
    intro h
    apply hden
    change 4*T = 0
    rw [h, mul_zero]
  have ht0 : 0 ≤ T := by
    dsimp only [T]
    positivity
  have ht : 0 < T := lt_of_le_of_ne ht0 htne.symm
  have he : ch02Branch1 q = 1 ∨ ch02Branch1 q = -1 := by
    unfold ch02Branch1
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hplus, hAT, hCT, hBT, hval⟩ :=
    p262d_transfer T (ch02Branch1 q) (ch02K q) ht hX hY he huval
  exact ⟨hG, hG2, hplus, hchi, hAT, hCT, hBT, hval⟩
