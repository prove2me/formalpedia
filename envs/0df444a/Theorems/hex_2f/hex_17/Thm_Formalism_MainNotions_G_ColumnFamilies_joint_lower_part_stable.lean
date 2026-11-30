-- Prove2me | Theorems.hex_2f.hex_17.Thm_Formalism_MainNotions_G_ColumnFamilies_joint_lower_part_stable
-- name    : Formalism.MainNotions.G.ColumnFamilies.joint_lower_part_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:11:57.301107+00:00
-- url     : https://prove2.me/theorems/2f1761f4-9e49-45b0-b740-389f0b639d07
-- title:
--   Column Families: joint lower part stable
-- statement:
--   The Column Families construction uses the joint lower part stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L135-L138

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

theorem Formalism.MainNotions.G.ColumnFamilies.joint_lower_part_stable (lam : ∀ i, Λ i) (i : κ) (a : Λ i) (x : V) (hx : x ∈ jointLowerPart J lam) :
    J.e i a x ∈ jointLowerPart J lam := by sorry
