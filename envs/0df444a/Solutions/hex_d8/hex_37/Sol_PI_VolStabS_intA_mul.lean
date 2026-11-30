-- Prove2me | solution 1 for PI.VolStabS.intA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:35:21.143219+00:00
-- url     : https://prove2.me/submissions/d6800294-e697-4aae-94ac-649aade25927

import Mathlib
import Definitions.hex_1f.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHL
import Definitions.hex_30.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVDx
import Definitions.hex_17.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_LocDensHH
import Theorems.hex_f7.hex_de.Thm_PI_VolStabS_intA_sum
import Theorems.hex_ba.hex_9b.Thm_PI_VolStabS_intA_smul
import Theorems.hex_a2.hex_2f.Thm_PI_VolStabS_intA_incl
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.VolFromSW
  Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d : ℕ}
  (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F))
variable {b v}
namespace PI.VolStabS
theorem _root_.solution (hg : ∀ k l m, algebraMap F (Fv F v) (b.repr (b k * b l) m) ∈
      v.adicCompletionIntegers F)
    {z w : Fv F v ⊗[F] E} (hz : intA b v z) (hw : intA b v w) : intA b v (z * w) := by

  have hB : ∀ k, (Algebra.TensorProduct.basis (Fv F v) b) k = inclR (Fv F v) (b k) := fun k => by
    rw [Algebra.TensorProduct.basis_apply]
    rfl
  rw [← (Algebra.TensorProduct.basis (Fv F v) b).sum_repr z,
    ← (Algebra.TensorProduct.basis (Fv F v) b).sum_repr w, Finset.sum_mul_sum]
  refine intA_sum _ _ fun k _ => intA_sum _ _ fun l _ => ?_
  rw [smul_mul_smul_comm, hB, hB, ← map_mul]
  exact intA_smul (mul_mem (hz k) (hw l)) (intA_incl _ (hg k l))
end PI.VolStabS
