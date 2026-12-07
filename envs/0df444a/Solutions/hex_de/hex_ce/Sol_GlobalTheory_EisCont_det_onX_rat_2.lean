-- Prove2me | solution 2 for GlobalTheory.EisCont.det_onX_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T20:47:11.322696+00:00
-- url     : https://prove2.me/submissions/f36bfbfe-c815-448e-abcf-c9d588382619

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_d8.hex_f5.Thm_GlobalTheory_MixModel_rat_injective
import Theorems.hex_fe.hex_0c.Thm_GlobalTheory_RegSW_mul_jX
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct Topology
open Filter NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.EisCont GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Core.Rk.SWLaw (dblDec zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EisCont
variable {D : D7}
namespace GlobalTheory.EisCont
theorem _root_.solution {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r) (q : stab d) (hq : (q : GA D T) ∈ GQ T) :
    ∃ u : D.host.Eˣ, Units.map (incA D : D.host.E →* AE D) u =
      Matrix.GeneralLinearGroup.det (onX d q) := by
  have hr : ∀ q : stab d, (q : GA D T) ∈ GQ T → (onX d q).1 ∈ ratMx D r r := fun q hq => by
    rw [eq_of_mul_jX d (mul_jX d q)]
    exact ratMx_mul ⟨_, rfl⟩ (ratMx_mul ((mem_GQ_iff T _).1 hq) ⟨_, rfl⟩)
  obtain ⟨A, hA⟩ := hr q hq
  obtain ⟨A', hA'⟩ := hr q⁻¹ ((GQ T).inv_mem hq)
  change rat A = _ at hA
  change rat A' = _ at hA'
  have hAA : A * A' = 1 := by
    apply rat_injective
    rw [rat_mul, rat_one, hA, hA', map_inv, Units.mul_inv]
  have hA'A : A' * A = 1 := by
    apply rat_injective
    rw [rat_mul, rat_one, hA, hA', map_inv, Units.inv_mul]
  refine ⟨⟨A.det, A'.det, by rw [← Matrix.det_mul, hAA, Matrix.det_one], by rw [← Matrix.det_mul, hA'A, Matrix.det_one]⟩,
    Units.ext ?_⟩
  change incA D A.det = (onX d q).1.det
  rw [← hA, RingHom.map_det]
  rfl
end GlobalTheory.EisCont
