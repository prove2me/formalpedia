-- Prove2me | Theorems.hex_27.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_Wb_isPrime_e730653df920
-- name    : P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_Wb_isPrime_e730653df920
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T04:43:03.078082+00:00
-- url     : https://prove2.me/theorems/27a364ff-6e88-4901-8fee-dca3588566be
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Spec Chart Wb is Prime e730653df920: P2 M Ground Theory Heights  Heights Vertical Spec Chart Wb is Prime e730653df920
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Spec Chart Wb is Prime e730653df920 construction uses the P2 M Ground Theory Heights  Heights Vertical Spec Chart Wb is Prime e730653df920 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/PSpecChartIso.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/PSpecChartIso.lean#L114-L116

import Mathlib
import Definitions.hex_91.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecMax
import Definitions.hex_cf.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PChartDomain
import Definitions.hex_18.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecChartIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Vertical.SpecChart
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
  (j : Fin n)
variable (W : Ideal (MvPolynomial (Fin n) (𝓞 K)))
variable {I W}

theorem P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_Wb_isPrime_e730653df920 [W.IsPrime] (hPW : integralModel I ≤ W) (hXj : X j ∉ W) : (Wb I j W).IsPrime := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Vertical».«SpecChart».«Wb_isPrime» := P2M_GroundTheory_Heights__Heights_Vertical_SpecChart_Wb_isPrime_e730653df920
