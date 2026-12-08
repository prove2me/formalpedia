-- Prove2me | Theorems.hex_32.hex_c0.Thm_GlobalTheory_CompanionTheory_LocHypProof_transport_unit
-- name    : GlobalTheory.CompanionTheory.LocHypProof.transport_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:07:34.434221+00:00
-- url     : https://prove2.me/theorems/32c09890-62be-5fb4-955f-4e67aa4d32f1
-- title:
--   Loc Hyp Proof: transport unit
-- statement:
--   The Loc Hyp Proof construction uses the transport unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHypothesesHold.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalHypothesesHold.lean#L35-L37

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_01.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGoodReductionStatement
import Definitions.hex_3e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFactsStatement
import Definitions.hex_76.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSupportFacts
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_e2.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquivStatement
import Definitions.hex_0e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitConditionsOfEquivStatement
import Definitions.hex_d6.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerIndexNeZeroStatement
import Definitions.hex_10.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTwistedDoubleCosetsStatement
import Definitions.hex_a2.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartLeStatement
import Definitions.hex_d5.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwapTwistCompactPartInProdStatement
import Definitions.hex_28.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonsplitPlacePairEquivStatement
import Definitions.hex_4d.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairLocalAuxiliaryStatementStatement
import Definitions.hex_4c.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairInvolutionContinuousStatement
import Definitions.hex_5f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RationalElementIntegralAlmostAllStatement
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyOfSectionPlacesStatement
import Definitions.hex_2e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionMeetsAbovePlaceStatement
import Definitions.hex_b6.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCharpolySeparableOfEllipticStatement
import Definitions.hex_c4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceLocalElementStatement
import Definitions.hex_3d.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHypothesesHold
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHypProof

theorem GlobalTheory.CompanionTheory.LocHypProof.transport_unit : ∀ {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (e : G ≃ₜ* G') (θ : G →* G) (θ' : G' →* G')
  (K : Subgroup G) (K' : Subgroup G') (d : G) (f : G → ℂ) (f' : G' → ℂ), (∀ x, e (θ x) = θ' (e x)) → (∀ x, x ∈ K ↔ e x ∈ K') →
  (∀ x, f x = f' (e x)) → UnitConds θ' K' (e d) f' → UnitConds θ K d f := by sorry
