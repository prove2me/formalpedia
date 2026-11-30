-- Prove2me | Theorems.hex_1b.hex_86.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locGL_val
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.locGL_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:01.305578+00:00
-- url     : https://prove2.me/theorems/1b8699c1-6ca2-5f58-93b5-0888beedb306
-- title:
--   Loc Flag Pf: loc GL val
-- statement:
--   The Loc Flag Pf construction uses the loc GL val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L96-L97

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.locGL_val (v : InfinitePlace E) (d : GL (Fin n) E) :
    (PositivityTheory.Rg.BcB.D4.locGL v d).val = d.val.map v.embedding := by sorry
