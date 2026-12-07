-- Prove2me | Theorems.hex_2e.hex_7d.Thm_GlobalTheory_CompanionTheory_SplitPi_Iwasawa_rWS_scale
-- name    : GlobalTheory.CompanionTheory.SplitPi.Iwasawa.rWS_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:49:01.506799+00:00
-- url     : https://prove2.me/theorems/2e7d2953-1930-56c8-af6f-7f2b09a1742e
-- title:
--   Iwasawa: r WS scale
-- statement:
--   The Iwasawa construction uses the r WS scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionIwasawaBound.lean#L47-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionIwasawaBound.lean#L47-L82

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_be.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedMaxCompactVector
import Definitions.hex_61.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionIwasawaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2 lc)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3.K.GL2LocalData
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPi GlobalTheory.CompanionTheory.SplitPi.Iwasawa
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitPi.Iwasawa.rWS_scale (χ : AddChar F Circle) {m m' : Matrix (Fin 2) (Fin 2) F} (hm : m.det = 1)
    (hm' : m'.det = 1) {z : F} (hz : z ≠ 0) (h0 : m 1 0 = z * m' 1 0) (h1 : m 1 1 = z * m' 1 1)
    (Φ : F × F → ℂ) :
    rWS χ m Φ 0 = (((modulus z : ℝ)⁻¹ : ℝ) : ℂ) * rWS χ m' Φ 0 := by sorry
