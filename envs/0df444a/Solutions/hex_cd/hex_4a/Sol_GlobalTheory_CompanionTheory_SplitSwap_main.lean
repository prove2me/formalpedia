-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitSwap.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:01:28.389208+00:00
-- url     : https://prove2.me/submissions/fbbb4dfd-833f-4a8c-b6c2-da22a79f316f

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_94.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralEqSumSmallerLevelStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_24.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PLocPrjGOfNotMem
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_1e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeIntegralFiniteSumStatement
import Definitions.hex_ea.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosetsStatement
import Definitions.hex_45.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMapStatement
import Definitions.hex_13.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactConjugacyTransversalStatement
import Definitions.hex_a8.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeConvolutionSupportStatement
import Definitions.hex_74.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfOpenLeStatement
import Definitions.hex_86.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistedCentralizerDiagonalStatement
import Definitions.hex_bd.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedOrbitalSwapConvolution
import Theorems.hex_ef.hex_1d.Thm_GlobalTheory_CompanionTheory_SplitSwap_core
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitSwap
open scoped Pointwise
variable {H : Type} [Group H]
local notation "dg" => (MonoidHom.prod (MonoidHom.id H) (MonoidHom.id H))
local notation "sw" => (MulEquiv.toMonoidHom (MulEquiv.prodComm : H × H ≃* H × H))
namespace GlobalTheory.CompanionTheory.SplitSwap
theorem _root_.solution : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (K L : Subgroup H) (N : H) (f₁ f₂ : H → ℂ),
  IsOpen (K : Set H) → IsCompact (K : Set H) → IsOpen (L : Set H) → L ≤ K → IsHecke L f₁ → IsHecke L f₂ → Good (MonoidHom.id H) K N →
  (∀ C : Set H, IsCompact C → ∃ D : Set H, IsCompact D ∧ ∀ x : H, x⁻¹ * N * x ∈ C → ∃ t ∈ twCent (MonoidHom.id H) N, ∃ d ∈ D, x = t * d) →
  twOrb ((MulEquiv.prodComm : H × H ≃* H × H).toMonoidHom) (K.prod K) (N, 1) (fun y => f₁ y.1 * f₂ y.2) =
    twOrb (MonoidHom.id H) K N (fun y => hint K fun z => f₁ z * f₂ (z⁻¹ * y)) := by
  intro H _ _ _ _ K L N f₁ f₂ hKo hKc hLo hLK h₁ h₂ hG hprop
  exact core K L N f₁ f₂ hKo hKc hLo hLK h₁ h₂ hG hprop _ (fun _ => rfl) _ (fun _ => rfl)
end GlobalTheory.CompanionTheory.SplitSwap
