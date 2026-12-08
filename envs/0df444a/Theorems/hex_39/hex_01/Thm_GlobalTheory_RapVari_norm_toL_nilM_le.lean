-- Prove2me | Theorems.hex_39.hex_01.Thm_GlobalTheory_RapVari_norm_toL_nilM_le
-- name    : GlobalTheory.RapVari.norm_toL_nilM_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T06:05:17.186227+00:00
-- url     : https://prove2.me/theorems/39013520-ac1f-5649-8221-10296b8efd6a
-- title:
--   Rap Vari: norm to L nil M le
-- statement:
--   The Rap Vari construction uses the norm to L nil M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeSmoothVariationAlongBoundedUnipotent.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelConeSmoothVariationAlongBoundedUnipotent.lean#L22-L30

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_32.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeLeOfBoundOnFiniteDirectionsStatement
import Definitions.hex_ac.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentConjConeDiagonalBoundStatement
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSubLeOfLieDerivativeUnipotentSegmentStatement
import Definitions.hex_25.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSlowlyIncreasing
import Definitions.hex_ac.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelConeSmoothVariationAlongBoundedUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
open GlobalTheory GlobalTheory.RapVari
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RapVari.norm_toL_nilM_le {r : ℕ} (x : BlockIx a r → Cinf E) :
    ‖toL (nilM x : Matrix (Fin a) (Fin a) (Cinf E))‖ ≤ ‖x‖ := by sorry
