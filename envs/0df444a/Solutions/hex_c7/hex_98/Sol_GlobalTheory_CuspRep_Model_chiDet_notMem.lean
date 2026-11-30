-- Prove2me | solution 1 for GlobalTheory.CuspRep.Model.chiDet_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:01:22.399973+00:00
-- url     : https://prove2.me/submissions/3f74ac73-b4ce-4677-830e-a4f925aaa526

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Theorems.hex_b4.hex_b1.Thm_GlobalTheory_ConstNotCusp_not_isCuspidal_oneFn
import Theorems.hex_3e.hex_22.Thm_GlobalTheory_CuspRep_mulChi_mul
import Theorems.hex_84.hex_f1.Thm_GlobalTheory_CuspRep_mulChi_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.Mem.Chr.CharModel
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspRep.Model
theorem _root_.solution (ha : 2 ≤ a) (π : CuspSub E a) (χ : HChar E) : mulChi a χ (oneFn E a) ∉ π.V := fun h => by
  have h1 := ((π.cusp _ h).mulChi χ⁻¹).2
  rw [← mulChi_mul, mul_inv_cancel, mulChi_one] at h1
  exact GlobalTheory.ConstNotCusp.not_isCuspidal_oneFn E a ha h1
end GlobalTheory.CuspRep.Model
