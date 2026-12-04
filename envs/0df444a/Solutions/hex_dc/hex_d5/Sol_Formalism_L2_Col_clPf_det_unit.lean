-- Prove2me | solution 1 for Formalism.L2.Col.clPf_det_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:53:28.380158+00:00
-- url     : https://prove2.me/submissions/35b98f43-06f6-4cef-9b9d-ddbbc991fb39

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_94.hex_97.Thm_Formalism_L2_Col_clPf_top_ob2M
import Theorems.hex_e5.hex_f5.Thm_Formalism_L2_Col_reducedMatrix_mul
import Theorems.hex_c8.hex_91.Thm_Formalism_L2_Col_reducedMatrix_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {k₀ n c : ℕ} (hk : k₀ ≤ n) {γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hγ : γ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1)) :
    IsUnit (clPfTop (n + c) (clPfRed P q k₀ c n c n γ.toLinearMap)).det := by
  rw [clPf_top_ob2M hk]
  refine Matrix.isUnit_det_of_right_inverse (B := ob2M P q γ⁻¹) ?_
  rw [← reducedMatrix_mul hq0 hγ (Subgroup.inv_mem _ hγ), mul_inv_cancel, reducedMatrix_one]
end Formalism.L2.Col
