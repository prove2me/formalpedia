-- Prove2me | solution 1 for GlobalTheory.SemiLocalFrame.exists_of_mem_semiLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:06:45.67602+00:00
-- url     : https://prove2.me/submissions/0eb9cd0d-ea56-45ff-b9cf-cbf533b810f4

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_45.hex_51.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemIffForallMemLocalizeRingOfIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Theorems.hex_bc.hex_e4.Thm_GlobalTheory_SemiLocalFrame_mem_span_semiLoc_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LocalLattice
noncomputable section
open GlobalTheory GlobalTheory.SemiLocalFrame
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
variable {E}
namespace GlobalTheory.SemiLocalFrame
theorem _root_.solution {z : E} (hz : z ∈ semiLoc E v) :
    ∃ s ∉ v.asIdeal, algebraMap (𝓞 F) (𝓞 E) s • z ∈ (1 : Submodule (𝓞 E) E) := by
  have h := mem_span_semiLoc_iff v (1 : Submodule (𝓞 E) E) z
  rw [Submodule.one_eq_span, Submodule.span_span_of_tower, Submodule.mem_span_singleton,
    ← Submodule.one_eq_span] at h
  exact h.1 ⟨⟨z, hz⟩, mul_one z⟩
end GlobalTheory.SemiLocalFrame
