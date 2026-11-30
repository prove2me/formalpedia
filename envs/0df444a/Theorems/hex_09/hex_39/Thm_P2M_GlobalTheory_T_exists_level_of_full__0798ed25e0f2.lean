-- Prove2me | Theorems.hex_09.hex_39.Thm_P2M_GlobalTheory_T_exists_level_of_full__0798ed25e0f2
-- name    : P2M_GlobalTheory_T_exists_level_of_full__0798ed25e0f2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:59.349045+00:00
-- url     : https://prove2.me/theorems/0939881d-31c1-4702-af29-fa60cbdc2799
-- title:
--   P2 M Global Theory T exists level of full  0798ed25e0f2: P2 M Global Theory T exists level of full  0798ed25e0f2
-- statement:
--   The P2 M Global Theory T exists level of full  0798ed25e0f2 construction uses the P2 M Global Theory T exists level of full  0798ed25e0f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelOfFullStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelOfFullStatement.lean#L10-L11

import Mathlib
import Definitions.hex_bc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelOfFull
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_f8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelOfFullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_level_of_full__0798ed25e0f2 : Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H), ∀ (g : ℕ) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), (∀ i j, D.EF (bas (Pi.single i 1)) (bas (Pi.single j 1)) = stdSymp g i j) → ∀ (K : Type) [Field K] [IsAlgClosed K] (o : Full D K) (M : ℕ), 0 < M → ∃ (hg : o.P.g = g) (lev : Out.Level o.P M (unitOn (o.I.ζ M))), (∀ i, levelBasis lev hg i = o.I.ev M (bas (Pi.single i 1))) ∧ ∀ c : Fin (2 * g) → ℤ, levelPoint lev hg (fun i => (c i : ZMod M)) = o.I.ev M (bas c) := by sorry

alias «GlobalTheory».«T».«exists_level_of_full'» := P2M_GlobalTheory_T_exists_level_of_full__0798ed25e0f2
