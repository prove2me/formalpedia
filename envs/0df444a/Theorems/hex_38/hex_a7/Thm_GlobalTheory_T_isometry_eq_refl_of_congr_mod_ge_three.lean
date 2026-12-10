-- Prove2me | Theorems.hex_38.hex_a7.Thm_GlobalTheory_T_isometry_eq_refl_of_congr_mod_ge_three
-- name    : GlobalTheory.T.isometry_eq_refl_of_congr_mod_ge_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T15:12:56.430933+00:00
-- url     : https://prove2.me/theorems/38a79af1-9ece-5f04-9ba9-8d88edb1a041
-- title:
--   T: isometry eq refl of congr mod ge three
-- statement:
--   The T construction uses the isometry eq refl of congr mod ge three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometryEqReflOfCongrModGeThreeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometryEqReflOfCongrModGeThreeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_8d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThreeStatement
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isometry_eq_refl_of_congr_mod_ge_three : ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (β : LinearMap.BilinForm ℤ X), (∀ x, x ≠ 0 → 0 < β x x) → ∀ (e : X ≃ₗ[ℤ] X), (∀ x y, β (e x) (e y) = β x y) → ∀ N : ℕ, 3 ≤ N → (∀ x, CongMod N (e x) x) → e = LinearEquiv.refl ℤ X := by sorry
