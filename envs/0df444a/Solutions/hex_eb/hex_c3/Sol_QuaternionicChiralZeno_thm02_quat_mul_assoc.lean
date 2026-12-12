-- Prove2me | solution 1 for QuaternionicChiralZeno.thm02_quat_mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:52:08.23165+00:00
-- url     : https://prove2.me/submissions/2b6121e7-7542-48e6-8689-841d85f0d288

import Definitions.hex_3e.hex_ac.Def_QuaternionicChiralZenoCurvature_8ET8R2

open QuaternionicChiralZeno QuaternionicChiralZeno.Quat

theorem solution (a b c : Quat) :
    (a.mul b).mul c = a.mul (b.mul c) := by
  cases a; cases b; cases c
  simp only [Quat.mul, Quat.mk.injEq]
  refine ⟨by grind, by grind, by grind, by grind⟩
