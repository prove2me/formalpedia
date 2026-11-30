-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.Orb.haarConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:30:40.502378+00:00
-- url     : https://prove2.me/submissions/241ce1b4-71ce-4c35-9e17-aa2521a2574e

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_bd.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_HaarConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
namespace UpperTheory.V.Z.Tf.Orb
theorem _root_.solution :
    UpperTheory.V.Z.Tf.Orb.HaarConj := by
  intro G _ _ _ _ _ _ _ _ H H' y hy μ hμ
  let e : H ≃ₜ* H' :=
    { toFun := fun x => ⟨y⁻¹ * x * y, (hy x).1 x.2⟩
      invFun := fun z => ⟨y * z * y⁻¹, (hy _).2 (by simp [mul_assoc])⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun x => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨μ.map e, e.isHaarMeasure_map μ, ?_⟩
  have he : Measurable (e : H → H') := (map_continuous e).measurable
  exact (Measure.map_map (g := fun x : H' => (x : G)) measurable_subtype_coe he).symm
end UpperTheory.V.Z.Tf.Orb
