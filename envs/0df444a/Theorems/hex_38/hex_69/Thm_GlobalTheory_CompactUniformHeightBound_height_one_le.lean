-- Prove2me | Theorems.hex_38.hex_69.Thm_GlobalTheory_CompactUniformHeightBound_height_one_le
-- name    : GlobalTheory.CompactUniformHeightBound.height_one_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:38.55466+00:00
-- url     : https://prove2.me/theorems/3869e1c8-3be6-5f4d-9fb9-ea06c01b5e4e
-- title:
--   Compact Uniform Height Bound: height one le
-- statement:
--   The Compact Uniform Height Bound construction uses the height one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUniformBound.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactUniformBound.lean#L9-L12

import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUniformBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompactUniformHeightBound
open Filter Topology

theorem GlobalTheory.CompactUniformHeightBound.height_one_le {E : Type} [Field E] [NumberField E] {a : ℕ}
    (y : GL (Fin a) (GlobalTheory.CuspRep.Cinf E)) : 1 ≤ GlobalTheory.CuspRep.height y := by sorry
