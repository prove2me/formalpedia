-- Prove2me | Theorems.hex_27.hex_a4.Thm_GlobalTheory_OrbitsGLParab_exists_decomp
-- name    : GlobalTheory.OrbitsGLParab.exists_decomp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:01:19.133483+00:00
-- url     : https://prove2.me/theorems/27a43f21-7b5e-5e13-9877-dea3ad17b2ec
-- title:
--   Orbits GLParab: exists decomp
-- statement:
--   The Orbits GLParab construction uses the exists decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L83-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlParabolicOrbitRepresentatives.lean#L83-L125

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_2c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlParabolicOrbitRepresentatives
import Theorems.hex_c5.hex_be.Thm_GlobalTheory_CoverDS_exists_decomp
import Theorems.hex_41.hex_87.Thm_GlobalTheory_InfAdeleCM_exists_decomp
import Theorems.hex_8c.hex_41.Thm_GlobalTheory_RealPar_KStabLie_exists_decomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.OrbitsGLParab
variable {k : Type} [Field k]
variable {n m : ℕ}

theorem GlobalTheory.OrbitsGLParab.exists_decomp (X : Matrix (Fin n) (Fin m) k) :
    ∃ (g : GL (Fin n) k) (s : Matrix (Fin n) (Fin m) k), (∀ i j, s i j = 0 ∨ s i j = 1) ∧
      X * clr X = (g : Matrix (Fin n) (Fin n) k) * s := by sorry
