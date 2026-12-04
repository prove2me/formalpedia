-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisThCDecay.summable_prod_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:45:43.474629+00:00
-- url     : https://prove2.me/submissions/2ab14b5a-bce8-4c1f-b6bd-c2b03f607bd8

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLeNormInfCModuleSectionMul
import Definitions.hex_66.hex_71.Def_GroundTheory_GlobalFields_TateThesis_TateThetaDecay
import Definitions.hex_3d.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailFurther
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay
import Theorems.hex_ab.hex_c2.Thm_UpperTheory_Reformulated_B_Yva3_main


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
omit [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.EisThCDecay
theorem _root_.solution {f : k → ℝ} (hf : Summable f) (h0 : ∀ a, 0 ≤ f a) :
    Summable fun ξ : ι → k ↦ ∏ i, f (ξ i) :=
  _root_.UpperTheory.Reformulated.B.Yva3.main hf h0
end GlobalTheory.CompanionTheory.EisThCDecay
