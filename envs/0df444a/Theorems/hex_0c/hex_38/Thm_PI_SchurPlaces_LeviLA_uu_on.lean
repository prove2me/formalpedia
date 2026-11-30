-- Prove2me | Theorems.hex_0c.hex_38.Thm_PI_SchurPlaces_LeviLA_uu_on
-- name    : PI.SchurPlaces.LeviLA.uu_on
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:51:23.897276+00:00
-- url     : https://prove2.me/theorems/0c38f8c0-86a5-5caf-9bb0-4ef0ceb4a89f
-- title:
--   Levi LA: uu on
-- statement:
--   The Levi LA construction uses the uu on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L305-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L305-L326

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r k : ℕ}
variable {ε} {e f : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {w : Fin k → Fin n → ℂ}
variable (U : (Matrix (Fin n) (Fin n) ℂ)ˣ)
variable {U}

theorem PI.SchurPlaces.LeviLA.uu_on (H : Frame ε e f z w) (hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * Formalism.REAL.Jm ε * U = Formalism.REAL.Jm ε)
    (hS : InS e z (U : Matrix (Fin n) (Fin n) ℂ)) (b c : Fin k) :
    hJ ε (uu (ε := ε) U w b) (uu (ε := ε) U w c) = if b = c then 1 else 0 := by sorry
