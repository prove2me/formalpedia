-- Prove2me | solution 1 for ChiralCurvatureRectification.cubic_trace_conservation_law
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:22:57.025739+00:00
-- url     : https://prove2.me/submissions/9b1dc4f7-dfc1-4926-86f8-19a12b810e5c

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution (tM3 tM2K tMK2 tK3 : ZOmega)
    (h1 : ZOmega.conj tM3 = tM3)
    (h2 : ZOmega.conj tM2K = ZOmega.neg tM2K)
    (h3 : ZOmega.conj tMK2 = tMK2)
    (h4 : ZOmega.conj tK3 = ZOmega.neg tK3) :
    let total := ZOmega.add (ZOmega.add tM3 (ZOmega.scale 3 tM2K))
                            (ZOmega.add (ZOmega.scale 3 tMK2) tK3)
    twoRe total = twoRe tM3 + 3 * twoRe tMK2 ∧
    (twoRe total = 0 ↔ twoRe tM3 + 3 * twoRe tMK2 = 0) := by
  intro total
  obtain ⟨a1, b1⟩ := tM3
  obtain ⟨a2, b2⟩ := tM2K
  obtain ⟨a3, b3⟩ := tMK2
  obtain ⟨a4, b4⟩ := tK3
  simp only [ZOmega.conj, ZOmega.neg, ZOmega.mk.injEq] at h1 h2 h3 h4
  have e : twoRe total = twoRe ⟨a1, b1⟩ + 3 * twoRe ⟨a3, b3⟩ := by
    simp only [total, twoRe, ZOmega.add, ZOmega.scale]
    omega
  exact ⟨e, by rw [e]⟩
