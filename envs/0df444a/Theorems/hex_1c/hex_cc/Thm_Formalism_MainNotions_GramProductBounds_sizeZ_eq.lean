-- Prove2me | Theorems.hex_1c.hex_cc.Thm_Formalism_MainNotions_GramProductBounds_sizeZ_eq
-- name    : Formalism.MainNotions.GramProductBounds.sizeZ_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:36:01.935954+00:00
-- url     : https://prove2.me/theorems/1cccfc9e-36ef-5b2f-bb3a-a3f0f4ca9e59
-- title:
--   Gram Product Bounds: size Z eq
-- statement:
--   The Gram Product Bounds construction uses the size Z eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L34-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GramProductLeHeightBoundTwo.lean#L34-L34

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)

theorem Formalism.MainNotions.GramProductBounds.sizeZ_eq (b C : ℝ) (Z : GramM D) : Cnt.sizeZ D b C Z = ∏ τ, Pt D b C Z τ := by sorry
