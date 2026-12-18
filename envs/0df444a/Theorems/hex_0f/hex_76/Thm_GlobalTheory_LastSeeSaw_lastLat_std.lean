-- Prove2me | Theorems.hex_0f.hex_76.Thm_GlobalTheory_LastSeeSaw_lastLat_std
-- name    : GlobalTheory.LastSeeSaw.lastLat_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:48:23.809316+00:00
-- url     : https://prove2.me/theorems/0f7637e9-0e35-557e-9178-d0f40c32127b
-- title:
--   Last See Saw: last Lat std
-- statement:
--   The Last See Saw construction uses the last Lat std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastSeesawLatticesNonzeroLineVacua.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastSeesawLatticesNonzeroLineVacua.lean#L125-L145

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_89.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumRestrictionRankZero
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
import Definitions.hex_1a.hex_91.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExtendByZeroTrivialDecomposition
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_02.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroLatticeVacuumSelfDualStatement
import Definitions.hex_c4.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalProjectionPreservesDepthLatticeStatement
import Definitions.hex_cf.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridCoreIffFirstRowExtByZeroStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNeZeroVacuumBesselLineLatticeRankZeroStatement
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastSeesawLatticesNonzeroLineVacua
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_a3.Thm_Formalism_FourierDecayAlt_P_RootChangeOfVariables_jac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.LastSeeSaw

theorem GlobalTheory.LastSeeSaw.lastLat_std : OnStd fun {D} _ _ _ {G} W F => (∀ ρ, 2 * ρ + 2 ≤ D.R.m → ∃ Φ₀, VacG W.ψ _ _ (lineLat F ρ) Φ₀ ∧ Φ₀ ≠ 0) ∧ ∀ (v : CoreVol G) h, LastLat W.ψ (F.jac v 0 h) F.oz (latRow G 0) (lineLat F 0) (latCore G 0) := by sorry
