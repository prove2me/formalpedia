-- Prove2me | Theorems.hex_04.hex_ee.Thm_GlobalTheory_CompanionTheory_EllLoc_csr_linear
-- name    : GlobalTheory.CompanionTheory.EllLoc.csr_linear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:49.817799+00:00
-- url     : https://prove2.me/theorems/04ee151c-3524-5de3-be51-2c475c277515
-- title:
--   Ell Loc: csr linear
-- statement:
--   The Ell Loc construction uses the csr linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticLocalIdentity.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EllipticLocalIdentity.lean#L25-L36

import Mathlib
import Definitions.hex_4a.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_WeylSplitting_WeylSplit
import Definitions.hex_2f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryLocalPointEqMapRational
import Definitions.hex_46.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EllipticLocalIdentity
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.G2
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EllLoc

theorem GlobalTheory.CompanionTheory.EllLoc.csr_linear (a : ℂ) (ha : ‖a‖ = 1) :
    C (starRingEnd ℂ ((X - C a : ℂ[X]).coeff 0)) * (X - C a) = ((X - C a : ℂ[X]).map (starRingEnd ℂ)).reverse := by sorry
