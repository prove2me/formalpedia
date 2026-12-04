-- Prove2me | solution 1 for GlobalTheory.FlagBundle.QuotDual.det_dualBlock_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:09:17.688929+00:00
-- url     : https://prove2.me/submissions/26453991-4d85-43d6-9b69-98dddb3b4926

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_99.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeDualBasisQuotientFrameBlock
import Theorems.hex_2e.hex_db.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_inv_mul
import Theorems.hex_5c.hex_57.Thm_GlobalTheory_FlagBundle_QuotDual_restBlock_inv
import Theorems.hex_35.hex_df.Thm_GlobalTheory_FlagBundle_QuotDual_par_generic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.QuotDual
variable {ι : Type} {m k : ι → ℕ} {K : Type} [Field K]
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
variable {M : RatModel F Ω} {S : Fr M m k} {A₀ : Mat m Ω}
namespace GlobalTheory.FlagBundle.QuotDual
theorem _root_.solution (τ : ι) (h₀ : A₀ ∈ S.S (genericPoint M.Z)) {z : M.Z} {A : Mat m Ω} (hA : A ∈ S.S z) :
    (dualBlock k τ A₀ A).det ≠ 0 := by
  have h := par_generic h₀ hA
  have e := congrArg Matrix.det (restBlock_inv_mul τ h)
  rw [Matrix.det_mul, Matrix.det_one] at e
  show ((restBlock k τ (A * A₀⁻¹))⁻¹).transpose.det ≠ 0
  rw [Matrix.det_transpose, restBlock_inv τ h]
  exact left_ne_zero_of_mul_eq_one e
end GlobalTheory.FlagBundle.QuotDual
