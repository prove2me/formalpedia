-- Prove2me | Theorems.hex_1e.hex_d1.Thm_GlobalTheory_CompanionTheory_ThetaFin_exists_finset_integral
-- name    : GlobalTheory.CompanionTheory.ThetaFin.exists_finset_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:12:37.872476+00:00
-- url     : https://prove2.me/theorems/1ed1c505-0842-5435-93d6-2cc05cd47515
-- title:
--   Theta Fin: exists finset integral
-- statement:
--   The Theta Fin construction uses the exists finset integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaLocallyConstantBounded.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaLocallyConstantBounded.lean#L71-L80

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_01.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetFinAtMemIntegralGL
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_ed.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyFinAtMemAndIntegralGL
import Definitions.hex_59.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaLocallyConstantStatement
import Definitions.hex_a8.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLocalThetaBoundedIntegralStatement
import Definitions.hex_32.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTwistedLocalThetaInTorusStatement
import Definitions.hex_c3.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicatorStatement
import Definitions.hex_88.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductThetaLocallyConstantBounded
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaFin
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.ThetaFin.exists_finset_integral (ξ : K) : ∃ T : Finset Pl, ∀ v ∉ T, ∀ w : PlK K,
    w.asIdeal.LiesOver v.asIdeal → algebraMap K (Kv K w) ξ ∈ 𝒪[Kv K w] := by sorry
