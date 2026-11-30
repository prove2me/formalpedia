-- Prove2me | solution 1 for Formalism.L2.DIV.sd_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:51:59.450547+00:00
-- url     : https://prove2.me/submissions/10d02480-38fc-4cb1-9bd5-94ba79a306ad

import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c4.hex_0d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaRoundFreeHolds
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_1a.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_StdDual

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
variable {K : Type} [Field K] [NumberField K]
namespace Formalism.L2.DIV
theorem _root_.solution {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module (𝓞 K) B] (φ : A →ₗ[ℤ] B) (S S' : Set A)
    (h : Submodule.span ℤ S = Submodule.span ℤ S') :
    Submodule.span (𝓞 K) (φ '' S) = Submodule.span (𝓞 K) (φ '' S') := by
  rw [← Submodule.span_span_of_tower ℤ (𝓞 K) (φ '' S), ← Submodule.span_span_of_tower ℤ (𝓞 K) (φ '' S'),
    ← Submodule.map_span, ← Submodule.map_span, h]
end Formalism.L2.DIV
