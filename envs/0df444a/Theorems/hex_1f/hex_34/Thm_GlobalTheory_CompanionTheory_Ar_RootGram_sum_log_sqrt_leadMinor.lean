-- Prove2me | Theorems.hex_1f.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_RootGram_sum_log_sqrt_leadMinor
-- name    : GlobalTheory.CompanionTheory.Ar.RootGram.sum_log_sqrt_leadMinor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:50:47.095987+00:00
-- url     : https://prove2.me/theorems/1f34a0fb-8db8-5679-b2c1-834448fcc630
-- title:
--   Root Gram: sum log sqrt lead Minor
-- statement:
--   The Root Gram construction uses the sum log sqrt lead Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagWeightedDegreeSection.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagWeightedDegreeSection.lean#L54-L70

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_04.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorFlag
import Definitions.hex_e4.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PairSumFrameAtPointStatement
import Definitions.hex_7c.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_InteriorPointPolarisedStatement
import Definitions.hex_24.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramMatrixTwoFrames
import Definitions.hex_cb.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTrdegEqDimensionStatement
import Definitions.hex_ca.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagTrdegFormulaStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_9c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptAwayFromPrimesStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_5d.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagWeightedDegreeSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootGram

theorem GlobalTheory.CompanionTheory.Ar.RootGram.sum_log_sqrt_leadMinor {r : ℕ} {Γ : Matrix (Fin r) (Fin r) ℂ} (hΓ : Γ.PosDef) :
    ∑ k : Fin r, Real.log (Real.sqrt (leadMinor Γ ((k : ℕ) + 1) / leadMinor Γ k)) = Real.log ‖Γ.det‖ / 2 := by sorry
