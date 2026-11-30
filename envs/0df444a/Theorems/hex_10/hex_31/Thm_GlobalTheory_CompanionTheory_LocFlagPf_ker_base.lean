-- Prove2me | Theorems.hex_10.hex_31.Thm_GlobalTheory_CompanionTheory_LocFlagPf_ker_base
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.ker_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:02:54.911149+00:00
-- url     : https://prove2.me/theorems/10314a2a-352c-5982-ae27-d177f41f5708
-- title:
--   Loc Flag Pf: ker base
-- statement:
--   The Loc Flag Pf construction uses the ker base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L27-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L27-L43

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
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
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf

theorem GlobalTheory.CompanionTheory.LocFlagPf.ker_base {K L : Type} [Field K] [Field L] (ι : K →+* L) {k n : ℕ} (A : Matrix (Fin k) (Fin n) K)
    (z : Fin n → L) (hz : A.map ι *ᵥ z = 0) : z ∈ Submodule.span L (vm ι '' {x | A *ᵥ x = 0}) := by sorry
