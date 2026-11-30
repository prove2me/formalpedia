-- Prove2me | Theorems.hex_0e.hex_9a.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_iSup_components_iff
-- name    : Formalism.MainNotions.G.ColumnFamilies.mem_iSup_components_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:04:10.634681+00:00
-- url     : https://prove2.me/theorems/0e9a3e5b-5428-55e4-a71a-340ac0c97fec
-- title:
--   Column Families: mem i Sup components iff
-- statement:
--   The Column Families construction uses the mem i Sup components iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L15-L33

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
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {W : I → Submodule K V} {e : I → Module.End K V}

theorem Formalism.MainNotions.G.ColumnFamilies.mem_iSup_components_iff (h : DecSys W e) (pi : Set I) (x : V) : x ∈ (⨆ a ∈ pi, W a) ↔ ∀ a, a ∉ pi → e a x = 0 := by sorry
