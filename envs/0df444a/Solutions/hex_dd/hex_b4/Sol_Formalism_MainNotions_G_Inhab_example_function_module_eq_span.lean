-- Prove2me | solution 1 for Formalism.MainNotions.G.Inhab.example_function_module_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:51:37.563498+00:00
-- url     : https://prove2.me/submissions/88db5f18-db27-47dc-9e3a-dc155d223e16

import Definitions.hex_8d.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataRank
import Definitions.hex_ee.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExampleFunctionModuleEqSpan
import Theorems.hex_a7.hex_56.Thm_Formalism_MainNotions_G_Inhab_funMod_eq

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
theorem _root_.solution (h : HidaSetting p n' W Qq O Kf ι σ j w) (Hv : (places1 h).Tup → Submodule O (places1 h).Xsp)
    (h1 : ∀ L, (1 : (places1 h).Xsp) ∈ Hv L)
    (h2 : ∀ L, (places1 h).IsLatTup L → Hv L ≤ Submodule.span O {1}) :
    (gat1 h).funMod Hv = Submodule.span (gat1 h).O {oneG h} := by
  ext F
  unfold GAtP.funMod
  rw [Submodule.mem_pi, Submodule.mem_span_singleton]
  constructor
  · intro hF
    have := hF () (Set.mem_univ _)
    have h3 : (show (places1 h).Tup → (places1 h).Xsp from F ()) ∈ (level1 h).funMod Hv := this
    rw [funMod_eq h Hv h1 h2] at h3
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨c, funext fun _ => hc⟩
  · rintro ⟨c, rfl⟩ i _
    show (show O from c) • oneFn (places1 h) ∈ (level1 h).funMod Hv
    rw [funMod_eq h Hv h1 h2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
end Formalism.MainNotions.G.Inhab
