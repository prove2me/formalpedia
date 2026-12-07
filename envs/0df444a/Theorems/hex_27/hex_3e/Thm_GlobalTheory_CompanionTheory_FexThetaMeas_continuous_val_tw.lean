-- Prove2me | Theorems.hex_27.hex_3e.Thm_GlobalTheory_CompanionTheory_FexThetaMeas_continuous_val_tw
-- name    : GlobalTheory.CompanionTheory.FexThetaMeas.continuous_val_tw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:46.935485+00:00
-- url     : https://prove2.me/theorems/273e9b42-6421-5989-805a-9afa8c7cee65
-- title:
--   Fex Theta Meas: continuous val tw
-- statement:
--   The Fex Theta Meas construction uses the continuous val tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableLocalThetaCoefficient.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableLocalThetaCoefficient.lean#L17-L38

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_c6.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTwistedLocalThetaInTorus
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCoefficientMeasurableBounded
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalThetaCoefficient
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
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexThetaMeas

theorem GlobalTheory.CompanionTheory.FexThetaMeas.continuous_val_tw (K : Type) [Field K] [NumberField K] (c : HeckeCharacter K) (v : Pl)
    (L : LM c v) (hL : L.ok) (g : GL (Fin 2) (Qv v)) (ξ : K) :
    Continuous (fun τ : (Qv v)ˣ => (L.tw τ).val g ξ) := by sorry
