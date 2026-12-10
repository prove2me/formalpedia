-- Prove2me | Theorems.hex_3c.hex_15.Thm_GlobalTheory_TwU_CongTwo_val_cong_of_mul_eq
-- name    : GlobalTheory.TwU.CongTwo.val_cong_of_mul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:52:10.699356+00:00
-- url     : https://prove2.me/theorems/3c15cf83-22da-5cbb-9368-95599f2e585b
-- title:
--   Cong Two: val cong of mul eq
-- statement:
--   The Cong Two construction uses the val cong of mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalApproximationsDifferByCongruentToOne.lean#L12-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalApproximationsDifferByCongruentToOne.lean#L12-L72

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.CongTwo
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct

theorem GlobalTheory.TwU.CongTwo.val_cong_of_mul_eq {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {ι : Type} [Fintype ι]
    [DecidableEq ι] {c : K} (hc0 : c ≠ 0) (hc : v c < 1) {A B H : Matrix ι ι K}
    (hA : ∀ i j, v (c⁻¹ * (A - 1) i j) ≤ 1) (hB : ∀ i j, v (c⁻¹ * (B - 1) i j) ≤ 1) (hAH : A * H = B) (i j : ι) :
    v (c⁻¹ * (H - 1) i j) ≤ 1 := by sorry
