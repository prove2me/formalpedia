-- Prove2me | Theorems.hex_12.hex_e8.Thm_GlobalTheory_SatForm_scholzeWeinsteinB_of_subspaces
-- name    : GlobalTheory.SatForm.scholzeWeinsteinB_of_subspaces
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:58:00.302684+00:00
-- url     : https://prove2.me/theorems/12e85f5f-232e-549b-8650-b5e4ee569c11
-- title:
--   Sat Form: scholze Weinstein B of subspaces
-- statement:
--   The Sat Form construction uses the scholze Weinstein B of subspaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeOneTmulEqZeroIff.lean#L105-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseChangeOneTmulEqZeroIff.lean#L105-L125

import Mathlib
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_dd.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PDivisibleGroupsOverOC_97c621ad7119cb85
import Definitions.hex_bb.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleDifferentialsTorsionFreeStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeOneTmulEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SatForm

theorem GlobalTheory.SatForm.scholzeWeinsteinB_of_subspaces (hPD : GlobalTheory.Published.PrismaticDieudonneHodge)
    (hC : GlobalTheory.Published.PDivisibleGroupsOverOC) : GlobalTheory.Published.ScholzeWeinsteinB := by sorry
