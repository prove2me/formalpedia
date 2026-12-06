-- Prove2me | Theorems.hex_21.hex_b2.Thm_GlobalTheory_Div_coh_subsingleton_of_cls_eq
-- name    : GlobalTheory.Div.coh_subsingleton_of_cls_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:48.287519+00:00
-- url     : https://prove2.me/theorems/21b279ac-6fa7-5848-a8b5-372e1713a302
-- title:
--   Div: coh subsingleton of cls eq
-- statement:
--   The Div construction uses the coh subsingleton of cls eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologySubsingletonOfCechPicardClassEq.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CohomologySubsingletonOfCechPicardClassEq.lean#L14-L20

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologySubsingletonOfCechPicardClassEq
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
open GlobalTheory GlobalTheory.Div

theorem GlobalTheory.Div.coh_subsingleton_of_cls_eq : ∀ (X : Scheme.{0}) (M N : LB X) (hM : M.IsLB) (hN : N.IsLB),
    cls M hM = cls N hN → ∀ q : ℕ, Subsingleton (coh (LB.toMod M) q) →
      Subsingleton (coh (LB.toMod N) q) := by sorry
