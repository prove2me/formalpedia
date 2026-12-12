-- Prove2me | solution 2 for ChiralCurvatureRectification.cubic_trace_conservation_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:37:35.951732+00:00
-- url     : https://prove2.me/submissions/f55331fa-08e0-4ee8-9ce4-08e493220206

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
  cases tM3 with | mk a1 b1 =>
  cases tM2K with | mk a2 b2 =>
  cases tMK2 with | mk a3 b3 =>
  cases tK3 with | mk a4 b4 =>
  simp only [ZOmega.conj, ZOmega.neg, ZOmega.mk.injEq] at h1 h2 h3 h4
  have hre : twoRe total = twoRe ⟨a1, b1⟩ + 3 * twoRe ⟨a3, b3⟩ := by
    dsimp only [total, twoRe, ZOmega.add, ZOmega.scale]
    omega
  exact ⟨hre, by omega⟩
