-- Prove2me | solution 1 for Formalism.L2.Ker.xp_mem_congN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:14:48.277149+00:00
-- url     : https://prove2.me/submissions/177b88cb-28ae-4549-8126-4f9b7230807b

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
import Theorems.hex_37.hex_9a.Thm_Formalism_L2_Ker_xp_J_same
import Theorems.hex_d3.hex_0b.Thm_Formalism_L2_Ker_xp_J_eq
import Theorems.hex_9b.hex_06.Thm_Formalism_L2_Ker_xp_J_at_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.Ker
theorem _root_.solution (N k : ℕ) (a : Eˣ) (b b' : 𝓞 E) (hb : ((k : ℕ) : E) * ((a : E) - 1) = (b : E))
    (hb' : ((k : ℕ) : E) * (((a⁻¹ : Eˣ) : E) - 1) = (b' : E)) (g : FiniteAdeleRing (𝓞 F) F) (hg : g ∈ intAd F)
    (d : FiniteAdeleRing (𝓞 F) F) (hd : d = ((N * k : ℕ) : FiniteAdeleRing (𝓞 F) F) * g) (hdd : d * d = d)
    (u : (AfE F E)ˣ) (hu : (u : AfE F E) = xpJ d (a : E)) : u ∈ congN F E N := by
  obtain ⟨r, hr⟩ := xp_J_eq N k (a : E) b hb g hg d hd
  obtain ⟨r', hr'⟩ := xp_J_eq N k ((a⁻¹ : Eˣ) : E) b' hb' g hg d hd
  let u₀ : (RInt F E)ˣ :=
    { val := 1 + (N : RInt F E) * r
      inv := 1 + (N : RInt F E) * r'
      val_inv := Subtype.ext (by
        show ((1 + (N : RInt F E) * r : RInt F E) : AfE F E) * ((1 + (N : RInt F E) * r' : RInt F E) : AfE F E) = 1
        rw [← hr, ← hr', xp_J_same hdd, Units.mul_inv, xp_J_at_one])
      inv_val := Subtype.ext (by
        show ((1 + (N : RInt F E) * r' : RInt F E) : AfE F E) * ((1 + (N : RInt F E) * r : RInt F E) : AfE F E) = 1
        rw [← hr, ← hr', xp_J_same hdd, Units.inv_mul, xp_J_at_one]) }
  unfold congN congU
  rw [Subgroup.mem_map]
  refine ⟨u₀, (mem_kerRed _ u₀).2 ?_, Units.ext ?_⟩
  · show 1 + (N : RInt F E) * r - 1 ∈ _
    rw [add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · show ((1 + (N : RInt F E) * r : RInt F E) : AfE F E) = u
    rw [← hr, hu]
end Formalism.L2.Ker
