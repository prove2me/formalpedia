-- Prove2me | solution 1 for StandardModelGauge.curvature_covariant_under_constant_gauge_transform
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:11:48.181768+00:00
-- url     : https://prove2.me/submissions/b1f7b2cc-bdf6-43ff-8ac9-30239233e385

import Definitions.hex_88.hex_fb.Def_standardModelGaugeCurvature

set_option autoImplicit false

theorem solution (n : ℕ)
    (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (dA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (coupling : ℂ) (U V : Matrix (Fin n) (Fin n) ℂ)
    (hVU : V * U = 1) (μ ν : Fin 4) :
    standardModelGaugeCurvature n
        (standardModelConstantGaugeTransform n U V A)
        (standardModelConstantGaugeTransformDerivative n U V dA)
        coupling μ ν =
      U * standardModelGaugeCurvature n A dA coupling μ ν * V := by
  have hmul (B C : Matrix (Fin n) (Fin n) ℂ) :
      (U * B * V) * (U * C * V) = U * (B * C) * V := by
    calc
      (U * B * V) * (U * C * V) = U * B * (V * U) * C * V := by
        simp only [mul_assoc]
      _ = U * (B * C) * V := by
        rw [hVU]
        simp only [mul_one, mul_assoc]
  simp only [standardModelGaugeCurvature, standardModelConstantGaugeTransform,
    standardModelConstantGaugeTransformDerivative, hmul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
