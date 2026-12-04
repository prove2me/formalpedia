-- Prove2me | Theorems.hex_28.hex_4d.Thm_GlobalTheory_CompanionTheory_EisThCDecay_mulVec_scalC_mul
-- name    : GlobalTheory.CompanionTheory.EisThCDecay.mulVec_scalC_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:53:45.429665+00:00
-- url     : https://prove2.me/theorems/284d9c29-cdc0-5823-899d-03cdfcf19663
-- title:
--   Eis Th CDecay: mul Vec scal C mul
-- statement:
--   The Eis Th CDecay construction uses the mul Vec scal C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecay.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecay.lean#L22-L31

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_3d.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailFurther
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap nonZeroDivisors Pointwise
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
  GlobalTheory.CompanionTheory.EisRk1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisThCDecay
noncomputable section
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EisThCDecay.mulVec_scalC_mul (a : IdeleGroup k) (h : GL ι 𝔸[k]) (v : ι → 𝔸[k]) :
    ((scalC a * h : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ v =
      (a : 𝔸[k]) • ((h : Matrix ι ι 𝔸[k]) *ᵥ v) := by sorry
