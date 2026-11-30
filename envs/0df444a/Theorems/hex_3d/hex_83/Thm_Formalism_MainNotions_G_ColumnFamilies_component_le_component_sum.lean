-- Prove2me | Theorems.hex_3d.hex_83.Thm_Formalism_MainNotions_G_ColumnFamilies_component_le_component_sum
-- name    : Formalism.MainNotions.G.ColumnFamilies.component_le_component_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:30:36.854662+00:00
-- url     : https://prove2.me/theorems/3d830058-e8ec-59af-922e-7c49c0aaed8b
-- title:
--   Column Families: component le component sum
-- statement:
--   The Column Families construction uses the component le component sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L61-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L61-L61

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {κ : Type} {Λ : κ → Type} {X : Type}
  (J : JointData K V κ Λ X)

theorem Formalism.MainNotions.G.ColumnFamilies.component_le_component_sum (i : κ) (pi : Set (Λ i)) (a : Λ i) (ha : a ∈ pi) : J.W i a ≤ componentSum J i pi := by sorry
