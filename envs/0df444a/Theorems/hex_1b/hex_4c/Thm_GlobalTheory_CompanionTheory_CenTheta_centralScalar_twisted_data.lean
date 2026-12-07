-- Prove2me | Theorems.hex_1b.hex_4c.Thm_GlobalTheory_CompanionTheory_CenTheta_centralScalar_twisted_data
-- name    : GlobalTheory.CompanionTheory.CenTheta.centralScalar_twisted_data
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:40:31.223518+00:00
-- url     : https://prove2.me/theorems/1b4c731d-f8ab-5258-8d15-2af7114d2c83
-- title:
--   Cen Theta: central Scalar twisted data
-- statement:
--   The Cen Theta construction uses the central Scalar twisted data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralScalarEqWhittakerScalar.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CentralScalarEqWhittakerScalar.lean#L22-L29

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
import Definitions.hex_51.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalWhittakerCentralCharacterStatement
import Definitions.hex_64.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCentralCharacterAtZeroStatement
import Definitions.hex_ab.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormGlobalCentralScalarEqOneStatement
import Definitions.hex_c1.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundNumberField
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralScalarEqWhittakerScalar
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
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.CenTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta

theorem GlobalTheory.CompanionTheory.CenTheta.centralScalar_twisted_data {K : Type} [Field K] [NumberField K] {c : HeckeCharacter K} (n : ℤ) (t : ℝ)
    (M : ∀ v : Pl, LM c v) (Sv : Finset Pl) (m : Pl →₀ ℤ) (x : ∀ v : Sv, (Qv v.1)ˣ) (z : Jd) :
    u0 n t (twM M Sv m x) z = u0 n t M z := by sorry
