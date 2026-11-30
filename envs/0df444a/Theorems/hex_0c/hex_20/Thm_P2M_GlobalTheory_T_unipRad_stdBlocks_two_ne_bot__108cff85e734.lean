-- Prove2me | Theorems.hex_0c.hex_20.Thm_P2M_GlobalTheory_T_unipRad_stdBlocks_two_ne_bot__108cff85e734
-- name    : P2M_GlobalTheory_T_unipRad_stdBlocks_two_ne_bot__108cff85e734
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:32:13.113681+00:00
-- url     : https://prove2.me/theorems/0c20e891-9cda-5e87-9dcb-cf7c085d0520
-- title:
--   P2 M Global Theory T unip Rad std Blocks two ne bot  108cff85e734: P2 M Global Theory T unip Rad std Blocks two ne bot  108cff85e734
-- statement:
--   The P2 M Global Theory T unip Rad std Blocks two ne bot  108cff85e734 construction uses the P2 M Global Theory T unip Rad std Blocks two ne bot  108cff85e734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnipRadStdBlocksTwoNeBotStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnipRadStdBlocksTwoNeBotStatement.lean#L10-L11

import Mathlib
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipRadStdBlocksTwoNeBot
import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_d2.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipRadStdBlocksTwoNeBotStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_unipRad_stdBlocks_two_ne_bot__108cff85e734 : ∀ (R : Type) [CommRing R] [Nontrivial R] (n a b : ℕ) (h : ∑ i, ![a, b] i = n), 0 < a → 0 < b → unipRad R (stdBlocks ![a, b] h) ≠ ⊥ := by sorry

alias «GlobalTheory».«T».«unipRad_stdBlocks_two_ne_bot'» := P2M_GlobalTheory_T_unipRad_stdBlocks_two_ne_bot__108cff85e734
