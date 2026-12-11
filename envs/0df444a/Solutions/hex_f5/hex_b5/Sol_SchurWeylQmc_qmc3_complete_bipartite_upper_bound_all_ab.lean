-- Prove2me | solution 1 for SchurWeylQmc.qmc3_complete_bipartite_upper_bound_all_ab
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:09:16.761379+00:00
-- url     : https://prove2.me/submissions/6c32f8ae-d420-4d86-93f4-160c5e045f74

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0
import Theorems.hex_82.hex_0e.Thm_SchurWeylQmc_greedy_shift_2_to_1
import Theorems.hex_26.hex_cd.Thm_SchurWeylQmc_greedy_shift_3_to_1
import Theorems.hex_bc.hex_97.Thm_SchurWeylQmc_greedy_shift_3_to_2
import Theorems.hex_44.hex_9d.Thm_SchurWeylQmc_qmc3_case_m_saturated_two_rows
import Theorems.hex_31.hex_4b.Thm_SchurWeylQmc_qmc3_two_row_upper_bound

open SchurWeylQmc

theorem solution
    (m1 m2 m3 n1 n2 n3 l1 l2 l3 : Int)
    (hm : m1 ≥ m2 ∧ m2 ≥ m3 ∧ m3 ≥ 0)
    (hn : n1 ≥ n2 ∧ n2 ≥ n3 ∧ n3 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = m1 + m2 + m3 + n1 + n2 + n3)
    (hab : m1 + m2 + m3 ≥ n1 + n2 + n3)
    (hsub_m : m1 ≤ l1 ∧ m2 ≤ l2 ∧ m3 ≤ l3)
    (hsub_n : n1 ≤ l1 ∧ n2 ≤ l2 ∧ n3 ≤ l3)
    (hweyl : l3 ≤ m2 + n2 ∧ l3 ≤ m3 + n1) :
    qmc3Gain2 m1 m2 m3 n1 n2 n3 l1 l2 l3 ≤ 2 * (m1 + m2 + m3) := by
  let b : Int := n1 + n2 + n3
  by_cases hlb : l3 > b
  · -- Regime A: l3 > b. Push all of nu into (b, 0, 0), and push mu greedily to (l1, l2, l3 - b)!
    have hnu1 : c2_3 n1 n2 n3 ≤ c2_3 (n1 + n3) n2 0 := by
      have h := greedy_shift_3_to_1 n1 n2 n3 n3 (by omega) hn.2.2
      have hz : n3 - n3 = 0 := by omega
      rw [hz] at h; exact h
    have hnu2 : c2_3 (n1 + n3) n2 0 ≤ c2_3 b 0 0 := by
      have h := greedy_shift_2_to_1 (n1 + n3) n2 0 n2 (by omega) (by omega)
      have hb1 : n1 + n3 + n2 = b := by omega
      have hz : n2 - n2 = 0 := by omega
      rw [hb1, hz] at h; exact h
    -- For mu: since m1 <= l1, m2 <= l2, m3 >= l3 - n1 >= l3 - b,
    -- push (l1 - m1) into row 1 and (l2 - m2) into row 2 from row 3 (total = m3 - (l3 - b) >= 0)!
    have hm3ge : m3 ≥ l3 - b := by omega
    let d1 : Int := l1 - m1
    let d2 : Int := l2 - m2
    have hdsum : d1 + d2 = m3 - (l3 - b) := by omega
    have hmu1 : c2_3 m1 m2 m3 ≤ c2_3 l1 m2 (m3 - d1) := by
      have h := greedy_shift_3_to_1 m1 m2 m3 d1 (by omega) (by omega)
      have hl1eq : m1 + d1 = l1 := by omega
      rw [hl1eq] at h; exact h
    have hmu2 : c2_3 l1 m2 (m3 - d1) ≤ c2_3 l1 l2 (l3 - b) := by
      have h := greedy_shift_3_to_2 l1 m2 (m3 - d1) d2 (by omega) (by omega)
      have hl2eq : m2 + d2 = l2 := by omega
      have hm3eq : m3 - d1 - d2 = l3 - b := by omega
      rw [hl2eq, hm3eq] at h; exact h
    have hmono : qmc3Gain2 m1 m2 m3 n1 n2 n3 l1 l2 l3
        ≤ qmc3Gain2 l1 l2 (l3 - b) b 0 0 l1 l2 l3 := by
      unfold qmc3Gain2; omega
    have hexact : qmc3Gain2 l1 l2 (l3 - b) b 0 0 l1 l2 l3 = 2 * b * (b - l3 + 2) := by
      unfold qmc3Gain2 c2_3; grind
    have hle : 2 * b * (b - l3 + 2) ≤ 2 * b := by
      have h1 : 2 * b - 2 * b * (b - l3 + 2) = 2 * b * (l3 - b - 1) := by grind
      have hpos : 0 ≤ 2 * b * (l3 - b - 1) := Int.mul_nonneg (by omega) (by omega)
      omega
    omega
  · -- Regime B: l3 <= b. Eliminate n3 completely (since b <= a and l3 <= l1 -> b <= 2*l1)
    have hnb2l : b ≤ 2 * l1 := by omega
    let dn1 : Int := min (l1 - n1) n3
    let dn2 : Int := n3 - dn1
    have hns1 : c2_3 n1 n2 n3 ≤ c2_3 (n1 + dn1) n2 (n3 - dn1) :=
      greedy_shift_3_to_1 n1 n2 n3 dn1 (by omega) (by omega)
    have hns2 : c2_3 (n1 + dn1) n2 (n3 - dn1) ≤ c2_3 (n1 + dn1) (n2 + dn2) 0 := by
      have h := greedy_shift_3_to_2 (n1 + dn1) n2 (n3 - dn1) dn2 (by omega) (by omega)
      have hzero : n3 - dn1 - dn2 = 0 := by omega
      rw [hzero] at h; exact h
    -- Eliminate m3 into m1 then m2
    let dm1 : Int := min (l1 - m1) m3
    let dm2 : Int := min (l1 - m2) (m3 - dm1)
    have hms1 : c2_3 m1 m2 m3 ≤ c2_3 (m1 + dm1) m2 (m3 - dm1) :=
      greedy_shift_3_to_1 m1 m2 m3 dm1 (by omega) (by omega)
    have hms2 : c2_3 (m1 + dm1) m2 (m3 - dm1) ≤ c2_3 (m1 + dm1) (m2 + dm2) (m3 - dm1 - dm2) :=
      greedy_shift_3_to_2 (m1 + dm1) m2 (m3 - dm1) dm2 (by omega) (by omega)
    by_cases hm3rem : m3 - dm1 - dm2 = 0
    · have hms2' : c2_3 (m1 + dm1) m2 (m3 - dm1) ≤ c2_3 (m1 + dm1) (m2 + dm2) 0 := by
        rw [hm3rem] at hms2; exact hms2
      have hred : qmc3Gain2 m1 m2 m3 n1 n2 n3 l1 l2 l3
          ≤ qmc3Gain2 (m1 + dm1) (m2 + dm2) 0 (n1 + dn1) (n2 + dn2) 0 l1 l2 l3 := by
        unfold qmc3Gain2; omega
      have h := qmc3_two_row_upper_bound (m1 + dm1) (m2 + dm2) (n1 + dn1) (n2 + dn2) l1 l2 l3
        (by omega) (by omega) hl (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
      omega
    · have hm1l : m1 + dm1 = l1 := by omega
      have hm2l : m2 + dm2 = l1 := by omega
      have hl12 : l1 = l2 := by omega
      rw [hm1l] at hms1
      rw [hm1l, hm2l] at hms2
      have hsat := qmc3_case_m_saturated_two_rows (m3 - dm1 - dm2) n1 n2 n3 l1 l3
        (by omega) hn (by omega) (by omega)
      unfold qmc3Gain2 at hsat ⊢
      rw [← hl12]
      omega
