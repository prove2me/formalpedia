-- Prove2me | Theorems.hex_33.hex_ff.Thm_GlobalTheory_StabPair_stab
-- name    : GlobalTheory.StabPair.stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:02:32.410667+00:00
-- url     : https://prove2.me/theorems/33ffc7d1-12ce-5c2f-b087-29406c3e4398
-- title:
--   Stab Pair: stab
-- statement:
--   The Stab Pair construction uses the stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitStabilizerDeterminantCharacter.lean#L14-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitStabilizerDeterminantCharacter.lean#L14-L115

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitStabilizerDeterminantCharacter
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.StabPair

theorem GlobalTheory.StabPair.stab (k : Type) [Field k] (n x x' : ℕ) (hx : x < n) (t : kˣ) (X : Matrix (Fin n) (Fin (x + x')) k) :
    ∃ (g : GL (Fin n) k) (p : GlobalTheory.SmGL.parab k (GlobalTheory.ThK.MidJac.e2 x x')),
      (g : Matrix (Fin n) (Fin n) k) * X *
        Matrix.transpose ((p : GL (Fin (x + x')) k) : Matrix (Fin (x + x')) (Fin (x + x')) k) = X ∧
      Matrix.GeneralLinearGroup.det g *
        Matrix.GeneralLinearGroup.det (GlobalTheory.SmGL.leviProj k (GlobalTheory.ThK.MidJac.e2 x x') p 0) = t := by sorry
