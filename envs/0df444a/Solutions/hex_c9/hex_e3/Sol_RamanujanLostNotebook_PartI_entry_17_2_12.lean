-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_12
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:25:08.32884+00:00
-- url     : https://prove2.me/submissions/960aba8b-c19e-4184-b513-b2453114e193

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_d9.hex_e9.Def_RNotes_PartI_Chapter17_Entry_17_2_12
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_12`

Title: Eta quotient identity at n=7.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.12, p. 383.
Follows from: `RNotes.PartI.Chapter17.Entry_17_2_12.entry_17_2_12`. Proves statement def `RNotes.PartI.Chapter17.e17212` of Statements.lean, which is Entry 17.2.12 with u = set3u q 7, v = set3v q 7 (prefactor exponents 6/24 and 30/24); compared u, v and the equation term by term. Confidence high.
Difference: domain: the node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only (real negative w = Real.log q). Non-real w needs an extra analytic-continuation step (both sides holomorphic on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions: ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q c. For real w = Real.log q these agree (Euler product real at real arguments, exp (c w) = q ^ c), so the node's u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: the equation itself is the same polynomial identity in u and v (same u, v prefactors and exponents).
-/
namespace RamanujanLostNotebook.PartI
open UpperHalfPlane
open RNotes.PartI.Chapter02.ModularM57
open scoped BigOperators

-- Work directly at the upper-half-plane point corresponding to w.
private theorem entry17212_euler (q : ℂ) :
    eulerF q = RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct q := by
  unfold eulerF qPochInf RNotes.PartIII.Chapter06.EtaProductPhase.eulerProduct
  apply tprod_congr
  intro n
  rw [pow_succ']

private theorem entry17212_eta_at (w : ℂ) (τ : ℍ)
    (hτ : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = w) (a : ℝ) :
    ModularForm.eta ((a : ℂ) * (τ : ℂ)) =
      Complex.exp ((a : ℂ) / 24 * w) * eulerF (Complex.exp ((a : ℂ) * w)) := by
  have hp : (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (τ : ℂ)) / 12 =
      (a : ℂ) / 24 * w := by
    rw [← hτ] <;> ring
  have hq : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) * (τ : ℂ)) =
      (a : ℂ) * w := by
    rw [← hτ] <;> ring
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct]
  unfold RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct
    RNotes.PartIII.Chapter06.EtaProductPhase.q
  rw [hp, hq, ← entry17212_euler]

private theorem entry17212_eta_ratio (w : ℂ) (τ : ℍ)
    (hτ : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = w) (a b : ℝ) :
    ch17EtaQuotient w a b ((b-a)/24) =
      ModularForm.eta ((a : ℂ) * (τ : ℂ)) /
        ModularForm.eta ((b : ℂ) * (τ : ℂ)) := by
  have hp : Complex.exp ((b : ℂ) / 24 * w) =
      Complex.exp ((a : ℂ) / 24 * w) *
        Complex.exp ((((b-a)/24 : ℝ) : ℂ) * w) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast <;> ring
  unfold ch17EtaQuotient
  rw [entry17212_eta_at w τ hτ a, entry17212_eta_at w τ hτ b, hp]
  simp only [mul_assoc]
  exact (mul_div_mul_left _ _ (Complex.exp_ne_zero _)).symm

private theorem entry17212_eta_poly (τ : ℍ) :
    let a := ModularForm.eta (τ : ℂ)
    let b := ModularForm.eta (5*(τ : ℂ))
    let c := ModularForm.eta (7*(τ : ℂ))
    let d := ModularForm.eta (35*(τ : ℂ))
    a^5*b^5*c*d-5*a^3*b^3*c^3*d^3+49*a*b*c^5*d^5-
      b^6*c^6+5*a*b^5*c^5*d+5*a^5*b*c*d^5+a^6*d^6=0 := by
  have h := RNotes.PartI.Chapter17.M57Squared.etaM57_zero τ
  norm_num [etaM57,etaMonomial,row,r1,r5,r7,r35,Fin.sum_univ_succ] at h
  dsimp only
  linear_combination h

private theorem entry17212_poly_to_equation (a b c d : ℂ)
    (ha : a≠0) (hb : b≠0) (hc : c≠0) (hd : d≠0)
    (hp : a^5*b^5*c*d-5*a^3*b^3*c^3*d^3+49*a*b*c^5*d^5-
      b^6*c^6+5*a*b^5*c^5*d+5*a^5*b*c*d^5+a^6*d^6=0) :
    ((a/c)*(b/d))^2+(7/((a/c)*(b/d)))^2-5 =
      ((b/d)/(a/c))^3-((a/c)/(b/d))^3-
        5*(((b/d)/(a/c))^2+((a/c)/(b/d))^2) := by
  let L : ℂ := ((a/c)*(b/d))^2+(7/((a/c)*(b/d)))^2-5
  let R : ℂ := ((b/d)/(a/c))^3-((a/c)/(b/d))^3-
        5*(((b/d)/(a/c))^2+((a/c)/(b/d))^2)
  have he : (L-R)*(a*b*c*d)^3=0 := by
    calc
      _ = a^5*b^5*c*d-5*a^3*b^3*c^3*d^3+49*a*b*c^5*d^5-
        b^6*c^6+5*a*b^5*c^5*d+5*a^5*b*c*d^5+a^6*d^6 := by
        dsimp [L,R]
        field_simp [ha,hb,hc,hd] <;> ring
      _ = 0 := hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd)))

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open UpperHalfPlane
open RNotes.PartI.Chapter02.ModularM57
open scoped BigOperators
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 1 7 (6 / 24);
    let v : ℂ := ch17EtaQuotient w 5 35 (30 / 24);
    ((((u * v) ^ 2) + ((7 / (u * v)) ^ 2)) - 5) = ((((v / u) ^ 3) - ((u / v) ^ 3)) - (5 * (((v / u) ^ 2) + ((u / v) ^ 2)))) := by
  let z : ℂ := ⟨w.im / (2 * Real.pi), -w.re / (2 * Real.pi)⟩
  have hz : 0 < z.im := div_pos (neg_pos.mpr hw) (by positivity)
  let τ : ℍ := ⟨z, hz⟩
  have hτ : 2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) = w := by
    change 2 * (Real.pi : ℂ) * Complex.I * z = w
    apply Complex.ext <;> norm_num [z, Complex.mul_re, Complex.mul_im] <;>
      field_simp [Real.pi_ne_zero] <;> ring
  let a := ModularForm.eta (τ : ℂ)
  let b := ModularForm.eta (5 * (τ : ℂ))
  let c := ModularForm.eta (7 * (τ : ℂ))
  let d := ModularForm.eta (35 * (τ : ℂ))
  have ha : a ≠ 0 := ModularForm.eta_ne_zero τ.im_pos
  have hb : b ≠ 0 := ModularForm.eta_ne_zero (by
    change 0 < ((5 : ℂ) * (τ : ℂ)).im
    simpa [Complex.mul_im] using
      (mul_pos (by norm_num : (0 : ℝ) < 5) τ.im_pos))
  have hc : c ≠ 0 := ModularForm.eta_ne_zero (by
    change 0 < ((7 : ℂ) * (τ : ℂ)).im
    simpa [Complex.mul_im] using
      (mul_pos (by norm_num : (0 : ℝ) < 7) τ.im_pos))
  have hd : d ≠ 0 := ModularForm.eta_ne_zero (by
    change 0 < ((35 : ℂ) * (τ : ℂ)).im
    simpa [Complex.mul_im] using
      (mul_pos (by norm_num : (0 : ℝ) < 35) τ.im_pos))
  have hu : ch17EtaQuotient w 1 7 (6 / 24) = a / c := by
    simpa only [a,c,Complex.ofReal_one,Complex.ofReal_ofNat,one_mul,
      show (7 : ℝ)-1=6 by norm_num] using entry17212_eta_ratio w τ hτ 1 7
  have hv : ch17EtaQuotient w 5 35 (30 / 24) = b / d := by
    simpa only [b,d,Complex.ofReal_ofNat,
      show (35 : ℝ)-5=30 by norm_num] using entry17212_eta_ratio w τ hτ 5 35
  dsimp only
  rw [hu,hv]
  exact entry17212_poly_to_equation a b c d ha hb hc hd (entry17212_eta_poly τ)
