-- Prove2me | solution 1 for GlobalTheory.CovTop.gram_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:00:32.498861+00:00
-- url     : https://prove2.me/submissions/45a4ed49-b263-4b2d-949b-297f1becb404

import Mathlib
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CovolXOfCovol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowNormHasGramStatement
import Definitions.hex_c5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowLatticeFinitelyGeneratedStatement
import Definitions.hex_34.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowGoodLatticeNeBotStatement
import Definitions.hex_15.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowGoodWeightDictionaryStatement
import Definitions.hex_24.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramBoundStatement
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_T_row_good_lattice_ne_bot
import Theorems.hex_93.hex_fa.Thm_GlobalTheory_T_row_good_weight_dictionary
import Theorems.hex_a4.hex_73.Thm_GlobalTheory_T_row_lattice_finitely_generated
import Theorems.hex_02.hex_21.Thm_GlobalTheory_T_row_norm_has_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory GlobalTheory.CovTop
namespace GlobalTheory.CovTop
theorem _root_.solution (_h : Hypotheses2) : Gram :=
  ⟨1, one_pos, fun _ _ _ => ⟨⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩, fun _ _ _ _ =>
    ⟨0, le_rfl, 0, fun _ _ _ _ p hp i =>
      ⟨GlobalTheory.T.row_norm_has_gram p hp.1 hp.2 i, GlobalTheory.T.row_lattice_finitely_generated p hp.1 hp.2 i, GlobalTheory.T.row_good_lattice_ne_bot p hp.1 hp.2 i, GlobalTheory.T.row_good_weight_dictionary p hp.1 hp.2 i⟩⟩⟩⟩
end GlobalTheory.CovTop
