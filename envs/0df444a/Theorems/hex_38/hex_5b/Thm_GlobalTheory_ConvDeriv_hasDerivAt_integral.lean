-- Prove2me | Theorems.hex_38.hex_5b.Thm_GlobalTheory_ConvDeriv_hasDerivAt_integral
-- name    : GlobalTheory.ConvDeriv.hasDerivAt_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:35:05.260822+00:00
-- url     : https://prove2.me/theorems/385b4d9b-fb04-5191-b0dc-a156695238b2
-- title:
--   Conv Deriv: has Deriv At integral
-- statement:
--   The Conv Deriv construction uses the has Deriv At integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L57-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr.lean#L57-L104

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
import Definitions.hex_b0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopologyStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_c4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuousStatement
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvariantExtensionIntegrableOnCompact
import Definitions.hex_f1.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDerivAtConvolutionArchimedeanUnitaryLieAlgebr
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.ConvDeriv
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem GlobalTheory.ConvDeriv.hasDerivAt_integral [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    {c : ℝ → G} (hc : Continuous c) (h0 : c 0 = 1) (ha : ∀ a b, c (a + b) = c a * c b) {ψ ψ' : G → ℂ}
    (hψ : Continuous ψ) (hψ' : Continuous ψ') (hs : HasCompactSupport ψ)
    (hd : ∀ y, HasDerivAt (fun t => ψ ((c t)⁻¹ * y)) (ψ' y) 0)
    {f : G → V} (hf : AEStronglyMeasurable f μ) (hi : ∀ K, IsCompact K → IntegrableOn f K μ) (x : G) :
    HasDerivAt (fun t => ∫ z, ψ ((x * c t)⁻¹ * z) • f z ∂μ) (∫ z, ψ' (x⁻¹ * z) • f z ∂μ) 0 := by sorry
