-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_9_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:01:08.970697+00:00
-- url     : https://prove2.me/submissions/589f0482-0864-4246-b8b7-5eaddfbb128d

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Mathlib
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_9_a`

Title: Degree-8 elliptic modular identity, component a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.9, p. 386.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry1739aAux

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

noncomputable section

private lemma K_bridge (a : ℝ) (ha : 0 ≤ a) :
    ch17K a = completeEllipticK (Real.sqrt a) := by
  unfold ch17K completeEllipticK
  rw [Real.sq_sqrt ha]

private def nome (a : ℝ) : ℝ :=
  Real.exp (-Real.pi * (ch17K (1-a) / ch17K a))

private lemma uniform (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
    Real.sqrt a = thetaModulus (nome a) ∧
    Real.sqrt (1-a) = thetaComplement (nome a) ∧
    ch17K a = Real.pi/2 * thetaThree (nome a)^2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
  have hk1 : Real.sqrt a < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1-a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha0.le]
  have hn : ellipticNome (Real.sqrt a) = nome a := by
    unfold ellipticNome ratioNome nome
    rw [hc, ← K_bridge (1-a) (sub_nonneg.mpr ha1.le), ← K_bridge a ha0.le]
  have h := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at h
  rw [hn] at h
  obtain ⟨hq0, hq1, hk, hkc, hK⟩ := h
  exact ⟨hq0, hq1, hk, hc.symm.trans hkc, (K_bridge a ha0.le).trans hK⟩

private lemma same_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^2 = y^2) : x = y := by
  calc
    x = Real.sqrt (x^2) := (Real.sqrt_sq hx).symm
    _ = Real.sqrt (y^2) := congrArg Real.sqrt h
    _ = y := Real.sqrt_sq hy

private lemma root_four {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Real.sqrt s = t^2) : Real.rpow s (1/4:ℝ) = t := by
  have hp : s = t^4 := by
    calc
      s = (Real.sqrt s)^2 := (Real.sq_sqrt hs).symm
      _ = (t^2)^2 := congrArg (fun u : ℝ => u^2) h
      _ = _ := by ring
  calc
    Real.rpow s (1/4:ℝ) = Real.rpow (t^4) (1/4:ℝ) :=
      congrArg (fun u : ℝ => Real.rpow u (1/4:ℝ)) hp
    _ = t^(((4:ℕ):ℝ)*(1/4:ℝ)) :=
      (Real.rpow_natCast_mul ht 4 (1/4:ℝ)).symm
    _ = t^(1:ℝ) := congrArg (fun u : ℝ => t^u) (by norm_num)
    _ = t := Real.rpow_one t

private lemma root_eight {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Real.sqrt s = t^2) : Real.rpow s (1/8:ℝ) = Real.sqrt t := by
  have hp : s = t^4 := by
    calc
      s = (Real.sqrt s)^2 := (Real.sq_sqrt hs).symm
      _ = (t^2)^2 := congrArg (fun u : ℝ => u^2) h
      _ = _ := by ring
  calc
    Real.rpow s (1/8:ℝ) = Real.rpow (t^4) (1/8:ℝ) :=
      congrArg (fun u : ℝ => Real.rpow u (1/8:ℝ)) hp
    _ = t^(((4:ℕ):ℝ)*(1/8:ℝ)) :=
      (Real.rpow_natCast_mul ht 4 (1/8:ℝ)).symm
    _ = t^(1/2:ℝ) := congrArg (fun u : ℝ => t^u) (by norm_num)
    _ = Real.sqrt t := (Real.sqrt_eq_rpow t).symm

private lemma theta_geom (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q^2)^2 := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨_, h3, h4⟩ := theta_constants_pos q h0 h1
  obtain ⟨hd3, hd4, _⟩ := theta_duplication q h0 h1
  have hquart := theta_quartic (q^2) h20 h21
  apply same_sq (mul_nonneg h3.le h4.le) (sq_nonneg _)
  rw [mul_pow, hd3, hd4]
  linear_combination hquart

private lemma theta_four_diff (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaFour q = thetaThree (q^4) - thetaTwo (q^4) := by
  have h20 : 0 < q^2 := pow_pos h0 2
  have h21 : q^2 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  have h40 : 0 < q^4 := pow_pos h0 4
  have h41 : q^4 < 1 := pow_lt_one₀ h0.le h1 (by decide)
  obtain ⟨_, _, h4⟩ := theta_constants_pos q h0 h1
  obtain ⟨_, _, h24⟩ := theta_constants_pos (q^2) h20 h21
  obtain ⟨h42, h43, _⟩ := theta_constants_pos (q^4) h40 h41
  obtain ⟨_, hd4, _⟩ := theta_duplication q h0 h1
  obtain ⟨he3, he4, he2⟩ := theta_duplication (q^2) h20 h21
  rw [show (q^2)^2 = q^4 by ring] at he3 he4 he2
  have hdiff : 0 ≤ thetaThree (q^4) - thetaTwo (q^4) := by
    by_contra! hn
    have hh : 0 ≤ (thetaTwo (q^4)-thetaThree (q^4)) *
        (thetaTwo (q^4)+thetaThree (q^4)) :=
      mul_nonneg (by linarith only [hn]) (add_pos h42 h43).le
    have hpos : 0 < thetaFour (q^2)^2 := pow_pos h24 2
    nlinarith only [hh, he4, hpos]
  apply same_sq h4.le hdiff
  rw [hd4, he3, he2]
  ring

theorem finish (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hdegree : ch17Degree 8 a b) :
    Real.sqrt (ch17K a / ch17K b) * Real.rpow (1-a) (1/8:ℝ) +
      Real.rpow b (1/4:ℝ) = 1 := by
  let q := nome a
  let r := nome b
  have hratio : ch17K (1-b) / ch17K b =
      8 * (ch17K (1-a) / ch17K a) := by
    change (8:ℝ) * ch17K (1-a) / ch17K a = ch17K (1-b) / ch17K b at hdegree
    rw [mul_div_assoc] at hdegree
    exact hdegree.symm
  have hn : r = q^8 := by
    dsimp only [r, q, nome]
    rw [hratio, ← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  obtain ⟨hq0, hq1, _, hca, hKa⟩ := uniform a ha0 ha1
  obtain ⟨_, _, hsb, _, hKb⟩ := uniform b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change Real.sqrt (1-a) = thetaComplement q at hca
  change Real.sqrt b = thetaModulus r at hsb
  change ch17K a = Real.pi/2 * thetaThree q^2 at hKa
  change ch17K b = Real.pi/2 * thetaThree r^2 at hKb
  rw [hn] at hsb hKb
  unfold thetaModulus at hsb
  unfold thetaComplement at hca
  obtain ⟨_, hq3, hq4⟩ := theta_constants_pos q hq0 hq1
  have h20 : 0 < q^2 := pow_pos hq0 2
  have h21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have h80 : 0 < q^8 := pow_pos hq0 8
  have h81 : q^8 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  obtain ⟨_, _, h24⟩ := theta_constants_pos (q^2) h20 h21
  obtain ⟨hr2, hr3, _⟩ := theta_constants_pos (q^8) h80 h81
  have hbroot : Real.rpow b (1/4:ℝ) =
      thetaTwo (q^8)/thetaThree (q^8) :=
    root_four hb0.le (div_pos hr2 hr3).le
      (hsb.trans (div_pow (thetaTwo (q^8)) (thetaThree (q^8)) 2).symm)
  have haroot : Real.rpow (1-a) (1/8:ℝ) =
      Real.sqrt (thetaFour q/thetaThree q) :=
    root_eight (sub_nonneg.mpr ha1.le) (div_pos hq4 hq3).le
      (hca.trans (div_pow (thetaFour q) (thetaThree q) 2).symm)
  have hm : ch17K a / ch17K b =
      (thetaThree q / thetaThree (q^8))^2 := by
    rw [hKa, hKb]
    field_simp [Real.pi_ne_zero, hr3.ne'] <;> ring
  have hsm : Real.sqrt (ch17K a / ch17K b) =
      thetaThree q / thetaThree (q^8) := by
    rw [hm, Real.sqrt_sq (div_pos hq3 hr3).le]
  have hg : thetaThree q * Real.sqrt (thetaFour q / thetaThree q) =
      thetaFour (q^2) := by
    apply same_sq (mul_nonneg hq3.le (Real.sqrt_nonneg _)) h24.le
    rw [mul_pow, Real.sq_sqrt (div_pos hq4 hq3).le]
    calc
      thetaThree q^2 * (thetaFour q / thetaThree q) =
          thetaThree q * thetaFour q := by
        field_simp [hq3.ne'] <;> ring
      _ = _ := theta_geom q hq0 hq1
  have hd := theta_four_diff (q^2) h20 h21
  rw [show (q^2)^4 = q^8 by ring] at hd
  rw [hsm, haroot, hbroot]
  calc
    (thetaThree q / thetaThree (q^8)) *
        Real.sqrt (thetaFour q / thetaThree q) +
        thetaTwo (q^8)/thetaThree (q^8) =
      (thetaThree q * Real.sqrt (thetaFour q / thetaThree q) +
        thetaTwo (q^8))/thetaThree (q^8) := by
      field_simp [hr3.ne'] <;> ring
    _ = 1 := by
      rw [hg, hd]
      field_simp [hr3.ne'] <;> ring

end
end Entry1739aAux

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 8 a b) :
    let m : ℝ := ch17K a / ch17K b;
    (((Real.sqrt m) * (Real.rpow (1 - a) (1 / 8 : ℝ))) + (Real.rpow b (1 / 4 : ℝ))) = 1 := by
  exact Entry1739aAux.finish a b ha0 ha1 hb0 hb1 hdegree