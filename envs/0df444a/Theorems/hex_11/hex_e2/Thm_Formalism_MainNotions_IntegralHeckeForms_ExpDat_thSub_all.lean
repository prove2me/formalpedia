-- Prove2me | Theorems.hex_11.hex_e2.Thm_Formalism_MainNotions_IntegralHeckeForms_ExpDat_thSub_all
-- name    : Formalism.MainNotions.IntegralHeckeForms.ExpDat.thSub_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:53.007141+00:00
-- url     : https://prove2.me/theorems/11e2def8-d8a7-51d8-9b52-718e0dc63cef
-- title:
--   Exp Dat: th Sub all
-- statement:
--   The Exp Dat construction uses the th Sub all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/TwGood.lean#L75-L81

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂}
  {X : NTw D.R D.host D.what₂ D.LL0 N} (Y : NExp D.R D.host D.what₂ D.LL0 N X)
variable {Y}
variable (Y)
variable {Y}

theorem Formalism.MainNotions.IntegralHeckeForms.ExpDat.thSub_all (Sg0 : ∀ (i : X.Tw) (j : ℕ) (b : Bool), Set (Y.Dat i j b))
    (h : ∀ i, ∀ j ∈ Finset.Icc 1 D.R.m, ∀ b, ∀ a ∈ Sg0 i j b, DatOk Y i j b a) : ThSub Y (ExpDat.all Y) Sg0 := by sorry
