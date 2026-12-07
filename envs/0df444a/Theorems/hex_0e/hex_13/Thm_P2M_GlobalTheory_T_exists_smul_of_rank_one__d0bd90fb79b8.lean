-- Prove2me | Theorems.hex_0e.hex_13.Thm_P2M_GlobalTheory_T_exists_smul_of_rank_one__d0bd90fb79b8
-- name    : P2M_GlobalTheory_T_exists_smul_of_rank_one__d0bd90fb79b8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:52.232579+00:00
-- url     : https://prove2.me/theorems/0e13ac46-6246-5900-802d-a6608b8edb1c
-- title:
--   P2 M Global Theory T exists smul of rank one  d0bd90fb79b8: P2 M Global Theory T exists smul of rank one  d0bd90fb79b8
-- statement:
--   The P2 M Global Theory T exists smul of rank one  d0bd90fb79b8 construction uses the P2 M Global Theory T exists smul of rank one  d0bd90fb79b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulOfRankOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulOfRankOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOne
import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_smul_of_rank_one__d0bd90fb79b8 : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), D.p + D.q = 1 → ∀ γ : D.La →+ D.La, (∀ (s : 𝓞 E) (x : D.La), γ (s • x) = s • γ x) → ∃ g : 𝓞 E, ∀ x, γ x = g • x := by sorry

alias «GlobalTheory».«T».«exists_smul_of_rank_one'» := P2M_GlobalTheory_T_exists_smul_of_rank_one__d0bd90fb79b8
