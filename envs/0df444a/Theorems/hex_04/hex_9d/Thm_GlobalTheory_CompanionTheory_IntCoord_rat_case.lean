-- Prove2me | Theorems.hex_04.hex_9d.Thm_GlobalTheory_CompanionTheory_IntCoord_rat_case
-- name    : GlobalTheory.CompanionTheory.IntCoord.rat_case
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:41.060671+00:00
-- url     : https://prove2.me/theorems/049d259a-2941-5f34-89c4-72db3920ce02
-- title:
--   Int Coord: rat case
-- statement:
--   The Int Coord construction uses the rat case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralBasisLocalIntegrality.lean#L70-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralBasisLocalIntegrality.lean#L70-L121

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
open GroundTheory.Global.AdicLiesOver
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntCoord
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.IntCoord.rat_case (v : Pl) (β : Module.Basis (Fin 2) ℚ K) (hβ : IntB β) (ξ : K)
    (h : ∀ (w : PlK K) [w.asIdeal.LiesOver v.asIdeal], algebraMap K (Kv K w) ξ ∈ 𝒪[Kv K w])
    (i : Fin 2) : algebraMap ℚ (Qv v) (β.repr ξ i) ∈ 𝒪[Qv v] := by sorry
