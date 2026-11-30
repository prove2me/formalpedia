-- Prove2me | solution 2 for KColoringFaster.ListBootstrap.bootstrap_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:32:57.547336+00:00
-- url     : https://prove2.me/submissions/728b643e-35b9-4941-800b-5105301cc243

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_09.hex_4c.Def_KColoringFaster_ListBootstrap_Algorithms
import Definitions.hex_62.hex_4f.Def_KColoringFaster_ListBootstrap_TwoBlock
import Definitions.hex_c5.hex_86.Def_KCF_BSD_7

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem q0_facts (k r : ℕ) (β : ℝ) (hk : 1 ≤ k) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hrX : 4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r + 1 ≤ 2 ^ (r - 1)) :
    let q0 := (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8
    0 < q0 ∧ q0 ≤ 1 / 4 ∧ 1 ≤ ⌈1 / q0⌉₊ ∧ ⌈1 / q0⌉₊ ≤ 2 ^ (r - 1) ∧ 1 ≤ q0 * ⌈1 / q0⌉₊ := by
  intro q0
  have hq0p : 0 < q0 := by positivity
  have hinv : 1 / q0 = 4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r := by
    have h1 : (1 / 4 : ℝ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
    have h2 : (3 / 4 : ℝ) ^ r * (4 / 3) ^ r = 1 := by rw [← mul_pow]; norm_num
    have h3 : q0 * (4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r) = 1 := by
      show (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8 * (4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r) = 1
      calc (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8 * (4 ^ k * 64 / β * (4 / 3 : ℝ) ^ r)
          = ((1 / 4 : ℝ) ^ k * 4 ^ k) * ((3 / 4 : ℝ) ^ r * (4 / 3) ^ r) * (β / β) := by ring
        _ = 1 := by rw [h1, h2, div_self hβ.ne']; ring
    exact (eq_one_div_of_mul_eq_one_right h3).symm
  refine ⟨hq0p, ?_, ?_, ?_, ?_⟩
  · have h1 : (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
      calc (1 / 4 : ℝ) ^ k ≤ (1 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        _ = 1 / 4 := by norm_num
    have h2 : (3 / 4 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    show (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) / 8 ≤ 1 / 4
    have h3 : (0 : ℝ) ≤ (1 / 4) ^ k := by positivity
    have h4 : (0 : ℝ) ≤ (3 / 4) ^ r := by positivity
    have : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r ≤ 1 / 4 := by nlinarith
    have : (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (β / 8) ≤ 1 / 4 := by nlinarith
    linarith
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  · have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / q0 by positivity)
    rw [hinv] at h
    have : (⌈1 / q0⌉₊ : ℝ) < 2 ^ (r - 1) := by rw [hinv]; linarith
    exact_mod_cast this.le
  · have h := Nat.le_ceil (1 / q0)
    rw [div_le_iff₀ hq0p] at h
    linarith

theorem bootstrap_final (k : ℕ) (hk : 3 ≤ k) (β₀ : ℝ) (hβ₀ : 0 < β₀) (Δ₁ : ℕ) (CS : ℝ)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (cS : ℝ) (hcS : 0 < cS)
    (hLD : ∀ α Δ : ℝ, 0 < α → α ≤ 1 → 0 < Δ → ∃ C : ℝ, C < 2 ∧
      RandDecides encList ListInstance.n (fun I => MaxListLE k I ∧ IsBoundedGraph α Δ I.G)
        ListColorable (fun I => C ^ I.n) (expErr 1) zeroErr)
    (hTB : ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) →
        RandDecides encList ListInstance.n (MaxListLE k) ListColorable
          (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) := by
  obtain ⟨PT, pT, qT, hTB⟩ := hTB
  have hTB' : RandDecidesBy PT pT qT encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I) TTf
      (expErr 1) zeroErr := hTB
  have hβ : 0 < min β₀ 1 := lt_min hβ₀ one_pos
  have hβ1 : min β₀ 1 ≤ 1 := min_le_right _ _
  obtain ⟨r, hr1, hrX⟩ := r_exists (4 ^ k * 64 / min β₀ 1) (by positivity)
  obtain ⟨hq0p, hq01, hbb1, hbb, hqbb⟩ := q0_facts k r (min β₀ 1) (by omega) hβ hβ1 hrX
  obtain ⟨q0, hq0d⟩ : ∃ q0 : ℝ, q0 = (1 / 4 : ℝ) ^ k * (3 / 4 : ℝ) ^ r * (min β₀ 1 / 8) / 8 := ⟨_, rfl⟩
  rw [← hq0d] at hq0p hq01 hbb1 hbb hqbb
  obtain ⟨bb, hbbd⟩ : ∃ b, b = ⌈1 / q0⌉₊ := ⟨_, rfl⟩
  rw [← hbbd] at hbb1 hbb hqbb
  obtain ⟨R0, hR0d⟩ : ∃ R, R = ⌈4 / min β₀ 1⌉₊ := ⟨_, rfl⟩
  have hR0 : 4 / min β₀ 1 ≤ (R0 : ℝ) := by rw [hR0d]; exact Nat.le_ceil _
  have hR01 : 1 ≤ R0 := by
    have : (1 : ℝ) ≤ 4 / min β₀ 1 := by rw [le_div_iff₀ hβ]; linarith
    have : (1 : ℝ) ≤ R0 := by linarith
    exact_mod_cast this
  have hDl1 : 1 ≤ r * (1 + 4 * (k * Δ₁)) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨C0, hC02, PL, pL, qL, hLdec⟩ := hLD (1 / (R0 : ℝ)) ((r * (1 + 4 * (k * Δ₁)) : ℕ) : ℝ)
    (by have : (0 : ℝ) < R0 := by exact_mod_cast hR01
        positivity)
    (by rw [div_le_one (by exact_mod_cast hR01)]; exact_mod_cast hR01)
    (by exact_mod_cast hDl1)
  have hC0 : 0 < C0 := C_pos (k := k) (by omega) (by rw [div_le_one (by exact_mod_cast hR01)]; exact_mod_cast hR01)
    (by positivity) hLdec
  have hC1 : 1 ≤ max C0 1 := le_max_right _ _
  have hC2 : max C0 1 < 2 := max_lt hC02 (by norm_num)
  have hdec1 := rdb_mono hLdec (T' := fun J => (max C0 1) ^ J.n)
    (fun J => pow_le_pow_left₀ hC0.le (le_max_left _ _) _)
  obtain ⟨D0, hD0A, hD01, hD0B⟩ := D0_exists (2 ^ r * (k : ℝ) ^ (r + 1)) (max C0 1) (by positivity) hC1 hC2
    (⌈4 * ((r : ℝ) + 1) / min β₀ 1⌉₊ + r + 1)
  have hD0 : 4 * (r + 1) / min β₀ 1 ≤ (D0 : ℝ) := by
    have h1 := Nat.le_ceil (4 * ((r : ℝ) + 1) / min β₀ 1)
    have h2 : ((⌈4 * ((r : ℝ) + 1) / min β₀ 1⌉₊ : ℕ) : ℝ) ≤ D0 := by
      exact_mod_cast (show ⌈4 * ((r : ℝ) + 1) / min β₀ 1⌉₊ ≤ D0 by omega)
    linarith
  obtain ⟨L1, hL1A, hL11, hL1T, hL1σ⟩ := L1_exists r D0 CS (max C0 1) hr1 hD01 hCS1 hCS hC2
    (⌈(r : ℝ) / (2 * q0)⌉₊ + r)
  have hL1 : (r : ℝ) / (2 * q0) ≤ (L1 : ℝ) := by
    have h1 := Nat.le_ceil ((r : ℝ) / (2 * q0))
    have h2 : ((⌈(r : ℝ) / (2 * q0)⌉₊ : ℕ) : ℝ) ≤ L1 := by exact_mod_cast (show _ ≤ L1 by omega)
    linarith
  refine ⟨1 / ((D0 * L1 : ℕ) : ℝ), by
    have : (0 : ℝ) < ((D0 * L1 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    positivity, ?_⟩
  rintro ⟨PS, pS, qS, hseed⟩
  refine ⟨(mainP (MAIN (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1)
      ((qS.eval 1 + qL.eval 1 + qT.eval 1) * 4 ^ max qS.natDegree (max qL.natDegree qT.natDegree) + 2)
      (CPof PS + CPof PL + CPof PT) D0 L1 r bb (D0 * L1 + ⌈1 / cS⌉₊ + 1) k (r * (1 + 4 * (k * Δ₁))) R0
      PS PL PT).code).compile 0,
    pB ((qS.eval 1 + qL.eval 1 + qT.eval 1) * 4 ^ max qS.natDegree (max qL.natDegree qT.natDegree) + 2)
      (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1)
      (3 * (PS.length + PL.length + PT.length) + (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1) +
        r * (1 + 4 * (k * Δ₁)) + k + r + (D0 * L1 + ⌈1 / cS⌉₊ + 1) + 4296)
      (bb * 2 ^ (D0 * L1)) (D0 * L1 + ⌈1 / cS⌉₊ + 1) pS pL pT,
    qB ((qS.eval 1 + qL.eval 1 + qT.eval 1) * 4 ^ max qS.natDegree (max qL.natDegree qT.natDegree) + 2)
      (2 * max qS.natDegree (max qL.natDegree qT.natDegree) + 1) bb k
      ((CPof PS + CPof PL + CPof PT) + (D0 * L1 + ⌈1 / cS⌉₊ + 1) + r + D0 + L1 + bb + R0 +
        r * (1 + 4 * (k * Δ₁)) + k + 1000), fun I hI => ?_⟩
  exact inst_ok k Δ₁ r D0 L1 bb R0 (D0 * L1 + ⌈1 / cS⌉₊ + 1) (max qS.natDegree (max qL.natDegree qT.natDegree))
    (qS.eval 1 + qL.eval 1 + qT.eval 1) _ _ _ _ _ _ β₀ CS cS (max C0 1) q0 PS PL PT pS qS pL qL pT qT I hI hk hβ₀
    hr1 hbb1 hbb hqbb hq0p.le hq01 hq0d hR0 hR01 hC1 hC2 rfl hdec1 hD0 (by omega) hL1 (by omega) hL1T hD0B hL1σ
    hCS1 hCS hcS rfl (hseed I hI) hTB' (by omega) (by omega) (by omega) (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)) rfl rfl rfl
    rfl rfl

end KColoringFaster.ListBootstrap.BS
end


open Classical
open KColoringFaster.ListBootstrap
open CongruencyTU

theorem solution (k : ℕ) (hk : 3 ≤ k) (β₀ : ℝ) (hβ₀ : 0 < β₀) (Δ₁ : ℕ) (CS : ℝ)
    (hCS1 : 1 ≤ CS) (hCS : CS < 2) (cS : ℝ) (hcS : 0 < cS)
    (hLD : ∀ α Δ : ℝ, 0 < α → α ≤ 1 → 0 < Δ → ∃ C : ℝ, C < 2 ∧
      RandDecides encList ListInstance.n (fun I => MaxListLE k I ∧ IsBoundedGraph α Δ I.G)
        ListColorable (fun I => C ^ I.n) (expErr 1) zeroErr)
    (hTB : ∃ (P : Program) (p q : Polynomial ℕ),
      RandDecidesBy P p q encListQ (fun J => J.I.n) (fun _ => True) (fun J => ListColorable J.I)
        (fun J => (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card))
        (expErr 1) zeroErr) :
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ (P : Program) (p q : Polynomial ℕ), ∀ I : ListInstance, MaxListLE k I →
          AllRunsBounded P q (encList I) (budget p (encList I) (CS ^ I.n)) ∧
          ∀ w : Fin I.n → ℕ, IsListColoring I w → (badCount k Δ₁ I w : ℝ) ≤ β₀ * I.n →
            1 - expErr cS I.n ≤
              coinFrac P (encList I) (budget p (encList I) (CS ^ I.n)) (IsColoringOutput I)) →
        RandDecides encList ListInstance.n (MaxListLE k) ListColorable
          (fun I => (2 - ε) ^ I.n) (expErr 1) zeroErr) :=
  KColoringFaster.ListBootstrap.BS.bootstrap_final k hk β₀ hβ₀ Δ₁ CS hCS1 hCS cS hcS hLD hTB
