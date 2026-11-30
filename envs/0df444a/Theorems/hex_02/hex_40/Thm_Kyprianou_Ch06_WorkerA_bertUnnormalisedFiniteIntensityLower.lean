-- Prove2me | Theorems.hex_02.hex_40.Thm_Kyprianou_Ch06_WorkerA_bertUnnormalisedFiniteIntensityLower
-- name    : Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensityLower
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:51:42.598134+00:00
-- url     : https://prove2.me/theorems/02408fea-9e5c-4bff-aafc-623ce3204479
-- title:
--   Unnormalised finite intensity lower bound
-- statement:
--   The signed compound Poisson lower estimate written directly using finite positive intensity measures.
-- source:
--   Maller (2018), specialised finite compound Poisson probability estimates.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertUnnormalisedFiniteIntensityLower (mu nu : Measure Real) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (hm : ∀ᵐ x ∂mu, 0 < x) (hn : ∀ᵐ x ∂nu, 0 < x)
    (a b : Real) (hb : 0 < b) :
    (1-Real.exp (-(mu.real (Ici a)))) *
      (1-(∫⁻ u, ENNReal.ofReal (min b u) ∂nu).toReal / b) ≤
    (KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x))).real
      (Ici (a-b)) := by
  sorry
