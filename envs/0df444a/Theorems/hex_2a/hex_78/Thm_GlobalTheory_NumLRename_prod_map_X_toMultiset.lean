-- Prove2me | Theorems.hex_2a.hex_78.Thm_GlobalTheory_NumLRename_prod_map_X_toMultiset
-- name    : GlobalTheory.NumLRename.prod_map_X_toMultiset
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:07:09.912569+00:00
-- url     : https://prove2.me/theorems/2a78bbf1-a066-5827-8251-8bb81763ad7b
-- title:
--   Num LRename: prod map X to Multiset
-- statement:
--   The Num LRename construction uses the prod map X to Multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialNumeratorLinearExtension.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialNumeratorLinearExtension.lean#L13-L18

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.NumLRename

theorem GlobalTheory.NumLRename.prod_map_X_toMultiset {ι : Type} (m : ι →₀ ℕ) :
    ((Finsupp.toMultiset m).map MvPolynomial.X).prod = (MvPolynomial.monomial m 1 : MvPolynomial ι ℝ) := by sorry
