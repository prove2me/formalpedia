-- Prove2me | Theorems.hex_3c.hex_da.Thm_Formalism_MainNotions_G_ColumnFamilies_sub_projector_mem_strict
-- name    : Formalism.MainNotions.G.ColumnFamilies.sub_projector_mem_strict
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:35:06.911914+00:00
-- url     : https://prove2.me/theorems/3cdaf04a-ae7b-52eb-8e57-0853b780d97c
-- title:
--   Column Families: sub projector mem strict
-- statement:
--   The Column Families construction uses the sub projector mem strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L142-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L142-L160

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

theorem Formalism.MainNotions.G.ColumnFamilies.sub_projector_mem_strict (lam : ∀ i, Λ i) (k : κ) (x : V) (hx : x ∈ jointLowerPart J lam) :
    x - J.e k (lam k) x ∈ strictLowerPart J lam k := by sorry
