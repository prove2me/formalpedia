-- Prove2me | Theorems.hex_26.hex_a7.Thm_GlobalTheory_LvT_KerLat_exists_frame_ne
-- name    : GlobalTheory.LvT.KerLat.exists_frame_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:40:52.383509+00:00
-- url     : https://prove2.me/theorems/26a7862d-b0a9-5a08-8f8e-cd54e2263928
-- title:
--   Ker Lat: exists frame ne
-- statement:
--   The Ker Lat construction uses the exists frame ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L323-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimePowSmulMemValueLatticeErase.lean#L323-L359

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_6d.hex_13.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_NablaLTwist
import Definitions.hex_a6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeErase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.KerLat
open MvPolynomial Formalism.GradedWeylDivisibility
open Formalism.BasicNotions
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.KerLat.exists_frame_ne (hn : 0 < n) (p : LocF.PP Lc n) : ∃ h : GL (Fin n) Lc.K, Lc.IsFrame n h p.1.L ∧
    p.1.f ((h : Matrix (Fin n) (Fin n) Lc.K).mulVec (Pi.single ⟨0, hn⟩ 1)) ≠ 0 := by sorry
