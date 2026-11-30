-- Prove2me | Theorems.hex_13.hex_b9.Thm_P2M_GlobalTheory_T_offDiagonalRamified_bound_along_family__9370bc4cfa0c
-- name    : P2M_GlobalTheory_T_offDiagonalRamified_bound_along_family__9370bc4cfa0c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:40.333168+00:00
-- url     : https://prove2.me/theorems/13b94f89-9c95-5533-8e92-d85ed4685d24
-- title:
--   P2 M Global Theory T off Diagonal Ramified bound along family  9370bc4cfa0c: P2 M Global Theory T off Diagonal Ramified bound along family  9370bc4cfa0c
-- statement:
--   The P2 M Global Theory T off Diagonal Ramified bound along family  9370bc4cfa0c construction uses the P2 M Global Theory T off Diagonal Ramified bound along family  9370bc4cfa0c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalRamifiedBoundAlongFamilyStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OffDiagonalRamifiedBoundAlongFamilyStatement.lean#L8-L9

import Mathlib
import Definitions.hex_20.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamily
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_27.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OffDiagonalRamifiedBoundAlongFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_offDiagonalRamified_bound_along_family__9370bc4cfa0c : ∀ {eps : ℝ} (Fm : FamP eps), 0 < eps → eps < 1 / 52 → ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x, x0 ≤ x → ∀ hx : Fm.x1 < x, ∀ i : Fm.Ix x, Formalism.MainNotions.WeightDegreeSizes.DiscriminantOffsetBound (Fm.D x i) (Fm.L x i) C := by sorry

alias «GlobalTheory».«T».«offDiagonalRamified_bound_along_family'» := P2M_GlobalTheory_T_offDiagonalRamified_bound_along_family__9370bc4cfa0c
