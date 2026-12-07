-- Prove2me | Theorems.hex_3c.hex_da.Thm_GlobalTheory_CompanionTheory_TorusAverage_Gp_twM
-- name    : GlobalTheory.CompanionTheory.TorusAverage.Gp_twM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:23.749621+00:00
-- url     : https://prove2.me/theorems/3cdaf8b1-6a66-51f8-ad05-3dd1e6dd03a5
-- title:
--   Torus Average: Gp tw M
-- statement:
--   The Torus Average construction uses the Gp tw M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusAverageIdentity.lean#L65-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TorusAverageIdentity.lean#L65-L68

import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_7d.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusAverageIdentity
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusAverage
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.TorusAverage.Gp_twM {c : HeckeCharacter K} (M : ∀ v : Pl, LM c v) (Sv : Finset Pl)
    (m : Pl →₀ ℤ) (u : ∀ v : Sv, (Qv v.1)ˣ) : Gp (twM M Sv m u) = Gp M := by sorry
