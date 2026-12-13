-- Prove2me | solution 1 for KLP2012.Bridges.erlangCubicRoots
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:54:32.071486+00:00
-- url     : https://prove2.me/submissions/07e81153-9d67-4379-ba40-1f3035ac6601

import Mathlib

noncomputable section
open Set

private def poly (c t : ℝ) : ℝ := (c*t-101/10)*(1+t)^2+10

private theorem root_between (c l r : ℝ) (hlr : l ≤ r)
    (h : poly c l * poly c r ≤ 0) : ∃ t ∈ Icc l r, poly c t = 0 := by
  have hc : Continuous (poly c) := by unfold poly; fun_prop
  by_cases hl : poly c l ≤ 0
  · by_cases hr : 0 ≤ poly c r
    · exact intermediate_value_Icc hlr hc.continuousOn ⟨hl,hr⟩
    · have h0 : poly c l=0 := by
        by_contra hn
        exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg (lt_of_le_of_ne hl hn) (lt_of_not_ge hr))
      exact ⟨l,⟨le_rfl,hlr⟩,h0⟩
  · have hr : poly c r ≤ 0 := nonpos_of_mul_nonpos_right h (lt_of_not_ge hl)
    exact intermediate_value_Icc' hlr hc.continuousOn ⟨hr,(lt_of_not_ge hl).le⟩

theorem solution :
    (∃ a ∈ Icc (-149398168/10^8 : ℝ) (-149398166/10^8),
     ∃ b ∈ Icc (-6625987/10^8 : ℝ) (-6625985/10^8),
     ∃ p ∈ Icc (4887239/10^8 : ℝ) (4887241/10^8),
       ((2067/100:ℝ)*a-101/10)*(1+a)^2+10=0 ∧
       ((2067/100:ℝ)*b-101/10)*(1+b)^2+10=0 ∧
       ((2067/100:ℝ)*p-101/10)*(1+p)^2+10=0) ∧
    (∃ a ∈ Icc (-198729704/10^8 : ℝ) (-198729702/10^8),
     ∃ b ∈ Icc (-498245/10^8 : ℝ) (-498243/10^8),
     ∃ p ∈ Icc (12624227946/10^8 : ℝ) (12624227949/10^8),
       ((8/100:ℝ)*a-101/10)*(1+a)^2+10=0 ∧
       ((8/100:ℝ)*b-101/10)*(1+b)^2+10=0 ∧
       ((8/100:ℝ)*p-101/10)*(1+p)^2+10=0) := by
  obtain ⟨a,ha,Ha⟩ := root_between (2067/100) (-149398168/10^8) (-149398166/10^8)
    (by norm_num) (by norm_num [poly])
  obtain ⟨b,hb,Hb⟩ := root_between (2067/100) (-6625987/10^8) (-6625985/10^8)
    (by norm_num) (by norm_num [poly])
  obtain ⟨p,hp,Hp⟩ := root_between (2067/100) (4887239/10^8) (4887241/10^8)
    (by norm_num) (by norm_num [poly])
  obtain ⟨a',ha',Ha'⟩ := root_between (8/100) (-198729704/10^8) (-198729702/10^8)
    (by norm_num) (by norm_num [poly])
  obtain ⟨b',hb',Hb'⟩ := root_between (8/100) (-498245/10^8) (-498243/10^8)
    (by norm_num) (by norm_num [poly])
  obtain ⟨p',hp',Hp'⟩ := root_between (8/100) (12624227946/10^8) (12624227949/10^8)
    (by norm_num) (by norm_num [poly])
  exact ⟨⟨a,ha,b,hb,p,hp,Ha,Hb,Hp⟩,⟨a',ha',b',hb',p',hp',Ha',Hb',Hp'⟩⟩
