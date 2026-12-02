-- Prove2me | solution 1 for UnitaryProducts.Paper.HasLipschitzDerivative.continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:17:38.642023+00:00
-- url     : https://prove2.me/submissions/932ccdc8-f098-4c72-a52a-ea7f091aeb15

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary

set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
namespace HasLipschitzDerivative
theorem _root_.solution {H Hd : ℝ → 𝕄} {L : ℝ}
    (h : HasLipschitzDerivative H Hd L) : ContinuousOn H (Icc 0 1) :=
  fun s hs ↦ (h.1 s hs).continuousWithinAt
end HasLipschitzDerivative
end UnitaryProducts.Paper
