-- Prove2me | Theorems.hex_1d.hex_a1.Thm_GlobalTheory_UPel_HT_ES_uIdeal_sup_comap_bar_and_mul_le
-- name    : GlobalTheory.UPel.HT.ES.uIdeal_sup_comap_bar_and_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:48:41.742827+00:00
-- url     : https://prove2.me/theorems/1da166d4-f9a9-53fa-a9ff-7cb3a39b9e63
-- title:
--   ES: u Ideal sup comap bar and mul le
-- statement:
--   The ES construction uses the u Ideal sup comap bar and mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSystemRealStructure.lean#L8-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftSystemRealStructure.lean#L8-L72

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_3d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSystemRealStructure
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES

theorem GlobalTheory.UPel.HT.ES.uIdeal_sup_comap_bar_and_mul_le : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (r : ℤ) (w : Ideal (𝓞 D.F)), w ≠ ⊤ → uIdeal D r ≤ w → uIdeal D r ⊔ Ideal.comap D.bar (uIdeal D r) = ⊤ ∧ uIdeal D r * Ideal.comap D.bar (uIdeal D r) ≤ Ideal.span {(p : 𝓞 D.F)} := by sorry
