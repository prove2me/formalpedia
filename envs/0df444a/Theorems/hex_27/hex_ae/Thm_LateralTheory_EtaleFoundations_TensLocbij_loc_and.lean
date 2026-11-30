-- Prove2me | Theorems.hex_27.hex_ae.Thm_LateralTheory_EtaleFoundations_TensLocbij_loc_and
-- name    : LateralTheory.EtaleFoundations.TensLocbij.loc_and
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:30:27.13047+00:00
-- url     : https://prove2.me/theorems/27ae69d2-588d-5225-b7e1-1becb7832b29
-- title:
--   Tens Locbij: loc and
-- statement:
--   The Tens Locbij construction uses the loc and property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorLocallyBijectiveHolds.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TensorLocallyBijectiveHolds.lean#L14-L19

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ff.hex_a8.Def_Development_EtaleCohomology_TateTwists_TensorLocallyBijective
import Definitions.hex_ad.hex_b2.Def_Development_EtaleCohomology_TateTwists_TensorLocallyBijectiveHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensLocbij

theorem LateralTheory.EtaleFoundations.TensLocbij.loc_and {U : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h1 : Loc U P)
    (h2 : Loc U Q) : Loc U (fun V g => P V g ∧ Q V g) := by sorry
