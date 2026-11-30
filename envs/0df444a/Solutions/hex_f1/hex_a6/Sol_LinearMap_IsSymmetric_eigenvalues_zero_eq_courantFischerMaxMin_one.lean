-- Prove2me | solution 1 for LinearMap.IsSymmetric.eigenvalues_zero_eq_courantFischerMaxMin_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:26:54.836025+00:00
-- url     : https://prove2.me/submissions/06f8f0b9-e09d-48d0-8d98-b47b6115b235

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_4b.hex_e7.Thm_LinearMap_courantFischerMaxMin_one
import Theorems.hex_52.hex_62.Thm_LinearMap_IsSymmetric_eigenvalues_zero_eq_iSup_rayleighQuotient

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
open LinearMap.IsSymmetric
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E}
local notation "⟪" x ", " y "⟫" => inner 𝕜 x y
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ} [Nontrivial E]
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n + 1) :
    hT.eigenvalues hn 0 = LinearMap.courantFischerMaxMin T 1 := by
  calc
    hT.eigenvalues hn 0 =
        ⨆ x : { x : E // x ≠ 0 }, LinearMap.rayleighQuotient T x :=
      hT.eigenvalues_zero_eq_iSup_rayleighQuotient hn
    _ = LinearMap.courantFischerMaxMin T 1 := by
      rw [LinearMap.courantFischerMaxMin_one]
end LinearMap.IsSymmetric
