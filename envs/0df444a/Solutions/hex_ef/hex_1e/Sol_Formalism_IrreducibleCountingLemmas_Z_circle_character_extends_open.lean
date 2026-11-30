-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.Z.circle_character_extends_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T17:16:04.351688+00:00
-- url     : https://prove2.me/submissions/a508bcc4-be3f-4671-96a9-4484bc6773f9

import Definitions.hex_30.hex_f6.Def_Formalism_PadicSubsetSums_CentralIdempotents_FactorOverLocalSubalgebraMonic
import Definitions.hex_e0.hex_65.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZReuse
import Definitions.hex_da.hex_0b.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZCircleCharExtends
import Definitions.hex_d2.hex_04.Def_Formalism_PadicSubsetSums_StableGradedCounts_FactorOverLocalSubalgebra
import Definitions.hex_3a.hex_b8.Def_Formalism_PadicSubsetSums_StableGradedCounts_CharpolyFactorAnnihilator
import Definitions.hex_0d.hex_95.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZGoodCuspidal
import Definitions.hex_ae.hex_e9.Def_Formalism_PadicSubsetSums_StableGradedCounts_ZBrauerNesbitt
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Theorems.hex_6e.hex_2a.Thm_Formalism_IrreducibleCountingLemmas_Z_open_subgroup_continuous
import Theorems.hex_a4.hex_21.Thm_Formalism_IrreducibleCountingLemmas_Z_circle_character_extends


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.Z
namespace Formalism.IrreducibleCountingLemmas.Z
theorem _root_.solution : CircleCharExtendsOpen := by
  intro A _ _ _ U χ hU hχ
  obtain ⟨χ', h⟩ := circle_character_extends A U χ
  refine ⟨χ', open_subgroup_continuous A U χ' hU ?_, h⟩
  have : (fun u : U => χ' (u : A)) = χ := funext h
  rw [this]; exact hχ
end Formalism.IrreducibleCountingLemmas.Z
