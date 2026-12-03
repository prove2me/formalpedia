-- Prove2me | solution 1 for Formalism.L2.DIV.sd_span_bid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:11:14.457277+00:00
-- url     : https://prove2.me/submissions/c5aa306c-32c0-4d3d-8847-edb834e17283

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual
import Theorems.hex_f8.hex_20.Thm_Formalism_L2_DIV_sd_beta_span
import Theorems.hex_cc.hex_b4.Thm_Formalism_GradedWeylDivisibility_ldlat_map_bidet
import Theorems.hex_68.hex_af.Thm_Formalism_GradedWeylDivisibility_standardMonomialSpanDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable (K : Type) [Field K] [NumberField K] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (ν : Fin n → ℕ) :
    Submodule.span ℤ (bideterminantsOfShape ℚ ν) = Submodule.span ℤ (Set.range (sdBetaQ ν)) := by
  have h1 : Submodule.span ℤ (bideterminantsOfShape ℚ ν) = (Formalism.GradedWeylDivisibility.dualWeyl ℤ n n ν).map (Formalism.GradedWeylDivisibility.intQ n n) := by
    rw [Formalism.GradedWeylDivisibility.standardMonomialSpanDomain ℤ n n ν, Submodule.map_span]
    congr 1
    ext f
    constructor
    · rintro ⟨N, sz, hsz, I, h, rfl⟩
      exact ⟨_, ⟨N, sz, hsz, I, h, rfl⟩, Formalism.GradedWeylDivisibility.ldlat_map_bidet _ _ _ _⟩
    · rintro ⟨_, ⟨N, sz, hsz, I, h, rfl⟩, rfl⟩
      exact ⟨N, sz, hsz, I, h, Formalism.GradedWeylDivisibility.ldlat_map_bidet _ _ _ _⟩
  rw [h1, ← sd_beta_span, Submodule.map_span, ← Set.range_comp]
  rfl
end Formalism.L2.DIV
