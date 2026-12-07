-- Prove2me | Theorems.hex_3c.hex_e4.Thm_GlobalTheory_CompanionTheory_ThetaFin_measurable_tu
-- name    : GlobalTheory.CompanionTheory.ThetaFin.measurable_tu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:12:23.62904+00:00
-- url     : https://prove2.me/theorems/3ce47559-16c0-597e-8dbc-a26c47979b6a
-- title:
--   Theta Fin: measurable tu
-- statement:
--   The Theta Fin construction uses the measurable tu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaLocallyConstantBounded.lean#L57-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductThetaLocallyConstantBounded.lean#L57-L69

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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.ThetaFin.measurable_tu (Sv : Finset Pl) (m : Pl →₀ ℤ) (v : Pl) {f : (Qv v)ˣ → ℂ} (hf : Continuous f) :
    Measurable (fun u : ∀ v : Sv, (Qv v.1)ˣ => f (tu Sv m u v)) := by sorry
