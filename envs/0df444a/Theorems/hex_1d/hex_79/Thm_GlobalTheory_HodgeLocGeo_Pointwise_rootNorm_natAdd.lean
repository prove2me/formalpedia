-- Prove2me | Theorems.hex_1d.hex_79.Thm_GlobalTheory_HodgeLocGeo_Pointwise_rootNorm_natAdd
-- name    : GlobalTheory.HodgeLocGeo.Pointwise.rootNorm_natAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:21.100491+00:00
-- url     : https://prove2.me/theorems/1d79e465-28b2-5495-b09a-cda2fac9485e
-- title:
--   Pointwise: root Norm nat Add
-- statement:
--   The Pointwise construction uses the root Norm nat Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGramDeterminantBounds.lean#L30-L38

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_da.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRevStatement
import Definitions.hex_85.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedGramReEqSqStatement
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_62.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramDeterminantBounds
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
noncomputable section
open GlobalTheory GlobalTheory.HodgeLocGeo GlobalTheory.HodgeLocGeo.Pointwise

theorem GlobalTheory.HodgeLocGeo.Pointwise.rootNorm_natAdd {N j : ℕ} (hpq : j + (N - j) = N) (cW cΩ : ℝ)
    (GW : Matrix (Fin j) (Fin j) ℂ) (GΩ : Matrix (Fin (N - j)) (Fin (N - j)) ℂ)
    (Z : Matrix (Fin j) (Fin (N - j)) ℂ) (k : Fin (N - j)) :
    rootNorm N j cW cΩ GW GΩ Z (Fin.cast hpq (Fin.natAdd j k)) =
      (GlobalTheory.GradedNorm.grSq (oLine cΩ GΩ Z) (Fin.rev k))⁻¹ := by sorry
