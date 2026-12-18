-- Prove2me | Theorems.hex_24.hex_d0.Thm_GlobalTheory_T_ker_mod_eq_orthogonal_range_shear_add_nsmul
-- name    : GlobalTheory.T.ker_mod_eq_orthogonal_range_shear_add_nsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T01:45:52.803341+00:00
-- url     : https://prove2.me/theorems/24d031ea-db7f-5ac5-b91d-7a58da1c15e7
-- title:
--   T: ker mod eq orthogonal range shear add nsmul
-- statement:
--   The T construction uses the ker mod eq orthogonal range shear add nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerModEqOrthogonalRangeShearAddNsmulStatement.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerModEqOrthogonalRangeShearAddNsmulStatement.lean#L7-L12

import Mathlib
import Definitions.hex_17.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerModEqOrthogonalRangeShearAddNsmul
import Mathlib
import Definitions.hex_46.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivOfIsometryApply
import Definitions.hex_22.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerModEqOrthogonalRangeShearAddNsmulStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ker_mod_eq_orthogonal_range_shear_add_nsmul : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) {X : Type} [AddCommGroup X] [Module (𝓞 E) X]
    (y : D.La →ₗ[𝓞 E] X) (n : ℕ), 0 < n → ∀ Z Z' : Submodule (𝓞 E) D.La, IsOpp D Z Z' →
    (∀ x, ∃ b ∈ Z', ∃ e, y b = x + n • e) → ∀ t : Z →ₗ[𝓞 E] D.La, (∀ z : Z, t z - z ∈ perp D Z') →
    (∀ z z' : Z, D.EF (t z) (t z') = 0) → (∀ (z : Z) (a : D.La), (∃ e, y a = n • e) → (n : ℤ) ∣ D.EF (t z) a) →
    ∀ a, (∃ e, y a = n • e) ↔ ∃ b ∈ perp D (LinearMap.range t), ∃ e, a = b + n • e := by sorry
