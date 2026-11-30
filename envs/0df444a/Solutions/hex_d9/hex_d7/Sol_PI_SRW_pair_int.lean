-- Prove2me | solution 1 for PI.SRW.pair_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:16:55.771892+00:00
-- url     : https://prove2.me/submissions/9cbb707e-b7fb-4757-8214-b43eb407f153

import Mathlib
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Theorems.hex_35.hex_4e.Thm_P2M_PI_SRW_mem_dual_iff__cfc80ae26255
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.SRW
variable {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E)
namespace PI.SRW
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ) {x y : S.V}
    (hx : x ∈ Λ) (hy : y ∈ Λ) : ∃ o : 𝓞 E, algebraMap (𝓞 E) E o = S.hT y x := by
  have hx' : x ∈ Formalism.HermitianLatticesTheory.dual S.hT Λ := by
    rw [show Formalism.HermitianLatticesTheory.dual S.hT Λ = Λ from hU]
    exact hx
  exact (mem_dual_iff' S Λ x).mp hx' y hy
end PI.SRW
