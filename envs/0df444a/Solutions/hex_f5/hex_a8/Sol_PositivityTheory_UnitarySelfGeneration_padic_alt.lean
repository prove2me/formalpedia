-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.padic_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:45:31.340942+00:00
-- url     : https://prove2.me/submissions/d72126f3-69c7-4029-8ae9-d9a1a825faba

import Mathlib
import Definitions.hex_cb.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RealOfFixedByConjugations
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
import Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGLam
import Definitions.hex_a9.hex_11.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGTheta
import Definitions.hex_34.hex_f3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGStd
import Definitions.hex_f6.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGSemi
import Definitions.hex_c5.hex_b3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField TensorProduct
namespace PositivityTheory.UnitarySelfGeneration
section
variable {Z O L : Type} [CommRing Z] [CommRing O] [AddCommGroup L] [Module O L]
private theorem baseChange_antisymm_of_self_eq_zero (B : LinearMap.BilinForm ℤ L) (hB : ∀ x, B x x = 0) (u v : Z ⊗[ℤ] L) :
    B.baseChange Z u v = - B.baseChange Z v u := by
  have hs : ∀ x y, B x y = - B y x := by
    intro x y
    have h := hB (x + y)
    simp only [map_add, LinearMap.add_apply, hB, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z x =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul w y =>
      rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hs x y, neg_smul, mul_comm]
    | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw, neg_add]
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', neg_add]
end
end PositivityTheory.UnitarySelfGeneration
end

set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration
variable {Z O L : Type} [CommRing Z] [CommRing O] [AddCommGroup L] [Module O L]
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (B : LinearMap.BilinForm ℤ L) (hB : ∀ x, B x x = 0) (u : Z ⊗[ℤ] L) :
    B.baseChange Z u u = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul z x => rw [LinearMap.BilinForm.baseChange_tmul, hB, zero_smul]
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv]
    rw [baseChange_antisymm_of_self_eq_zero B hB u v]
    abel
end PositivityTheory.UnitarySelfGeneration
