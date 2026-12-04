-- Prove2me | Theorems.hex_13.hex_83.Thm_GlobalTheory_Poinc_Origin_exists_sec_value_ne_zero
-- name    : GlobalTheory.Poinc.Origin.exists_sec_value_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:36:55.123395+00:00
-- url     : https://prove2.me/theorems/13833d6d-b16c-59f9-9f3e-7e2b8a2eee68
-- title:
--   Origin: exists sec value ne zero
-- statement:
--   The Origin construction uses the exists sec value ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerSectionNonzeroAtOrigin.lean#L16-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundlePowerSectionNonzeroAtOrigin.lean#L16-L46

import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EndoEqOfSections
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslates
import Definitions.hex_09.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundlePowerSectionNonzeroAtOrigin
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Origin
open GlobalTheory.UT.CoefBasic

theorem GlobalTheory.Poinc.Origin.exists_sec_value_ne_zero : LL → ∀ (R : Type) [CommRing R] [IsDomain R] (A : PolAV (Spec (CommRingCat.of (FractionRing R)))) (F : Type) [Field F] [Algebra (FractionRing R) F] (ρ : LB.Gen (A.L.pull (eSec A.A))), ρ.IsGen → ∀ k : ℕ, 4 ≤ k → ∃ (t : SecA A F k) (c : F), c ≠ 0 ∧ ∀ z J, Good A.L z J → sA t (ptSecT A.A 1).left z J = @id ((TFK (R := R) F).left.presheaf.stalk z) (cst (R := R) F z c) * (val (rigT A.A A.L ρ (TFK (R := R) F) (k : ℤ)) (𝟙 _) z J).val := by sorry
