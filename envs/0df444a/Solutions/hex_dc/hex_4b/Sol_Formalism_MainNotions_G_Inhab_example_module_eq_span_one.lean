-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.example_module_eq_span_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:31.701956+00:00
-- url     : https://prove2.me/submissions/bbebcd6b-9d6c-4137-8dc9-e1768f0c5ccc

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Theorems.hex_dd.hex_b4.Thm_Formalism_MainNotions_G_Inhab_example_function_module_eq_span
import Theorems.hex_d3.hex_15.Thm_Formalism_MainNotions_G_Inhab_HtupW_le_const
import Theorems.hex_2f.hex_4c.Thm_Formalism_MainNotions_G_Inhab_one_mem_HtupW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
namespace Formalism.MainNotions.G.Inhab
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) : (gat1 h).M = Submodule.span (gat1 h).O {oneG h} :=
  example_function_module_eq_span h _ (one_mem_HtupW (places1 h) fun _ => rfl) (HtupW_le_const (gat1 h) fun _ => rfl)
end Formalism.MainNotions.G.Inhab
