-- Prove2me | solution 1 for GlobalTheory.HermTools.extLat_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:21.521485+00:00
-- url     : https://prove2.me/submissions/409d539f-82c5-4f0a-a307-83b8193e8d44

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Definitions.hex_a6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndepBaseChange
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_a0.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentPullChart
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open NumberField
variable {K E : Type*} [Field K] [Field E] {X X' : Type*} [AddCommGroup X] [Module K X] [AddCommGroup X']
  [Module E X'] {j : K →+* E} (ι : X →ₛₗ[j] X')
variable [Module (𝓞 K) X] [IsScalarTower (𝓞 K) K X] [Module (𝓞 E) X'] [IsScalarTower (𝓞 E) E X']
namespace GlobalTheory.HermTools
theorem _root_.solution (S : Set X) : extLat ι (Submodule.span (𝓞 K) S) = Submodule.span (𝓞 E) (ι '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact map_zero ι ▸ zero_mem _
  | add a b _ _ ha hb => exact map_add ι a b ▸ add_mem ha hb
  | smul c a _ ha =>
    rw [← algebraMap_smul K, map_smulₛₗ]
    exact algebraMap_smul E (RingOfIntegers.mapRingHom j c) (ι a) ▸ Submodule.smul_mem _ _ ha
end GlobalTheory.HermTools
