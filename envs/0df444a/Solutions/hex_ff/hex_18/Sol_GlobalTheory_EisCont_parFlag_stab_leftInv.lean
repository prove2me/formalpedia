-- Prove2me | solution 1 for GlobalTheory.EisCont.parFlag_stab_leftInv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:46:44.603768+00:00
-- url     : https://prove2.me/submissions/f0aca4a1-a1a2-4a0a-8cc9-a1619257ed7b

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerInductionLaw
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_de.hex_ce.Thm_GlobalTheory_EisCont_det_onX_rat
import Theorems.hex_c3.hex_74.Thm_GlobalTheory_EisCont_indLaw_inv
import Theorems.hex_31.hex_58.Thm_GlobalTheory_EisCont_mem_stab_onX_of_mul
import Theorems.hex_f5.hex_d0.Thm_GlobalTheory_EisCont_parFlag_zero_eq_stab
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_UAut_lower_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open scoped NNReal Matrix TensorProduct Topology
open Filter NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.EisCont GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine
open GlobalTheory.Core.Rk.SWLaw (dblDec zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.EisCont
variable {D : D7}
theorem leftInv_leftGrp_of_indLaw {T T₀ : HSp D} {r : ℕ} (d : HypDec T T₀ r) {μ : (AE D)ˣ →* Circle}
    (hμ : IsHeckeChar D μ) {t : ℂ} {φ : GA D T → ℂ} (hφ : IndLaw (absDet d) (detChar d μ) t φ) :
    GlobalTheory.AutomorphicL2Unitary.LeftInv (leftGrp D.sp.cm.sig T.gram d.e fun _ => 0) φ := by
  let H : Subgroup (GA D T) :=
    { carrier := {γ | ∀ g, φ (γ * g) = φ g}
      one_mem' := fun g => by rw [one_mul]
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha g => by rw [← ha, mul_inv_cancel_left] }
  have hH : (leftGrp D.sp.cm.sig T.gram d.e fun _ => 0) ≤ H := by
    refine sup_le ((Subgroup.closure_le _).2 fun u hu => ?_) fun γ hγ => ?_
    · obtain ⟨A, hA, e⟩ := lower_iff.1 hu.1
      rw [show A = 0 from Matrix.ext fun j i => hA j i le_rfl, Matrix.mul_zero, Matrix.sub_mul, Matrix.one_mul,
        sub_eq_zero] at e
      obtain ⟨hp, h1⟩ := mem_stab_onX_of_mul d (p := u) (b := 1) (e.trans (Matrix.mul_one _).symm)
      refine indLaw_inv hφ ⟨u, hp⟩ ?_ ?_
      · rw [detChar, MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, map_one]
      · rw [absDet, MonoidHom.comp_apply, MonoidHom.comp_apply, h1, map_one, map_one]
    · have hp : γ ∈ stab d := parFlag_zero_eq_stab d ▸ hγ.2
      obtain ⟨u, hu⟩ := det_onX_rat d ⟨γ, hp⟩ hγ.1
      refine indLaw_inv hφ ⟨γ, hp⟩ ?_ ?_
      · rw [detChar, MonoidHom.comp_apply, MonoidHom.comp_apply, ← hu]
        exact hμ.2 u
      · rw [absDet, MonoidHom.comp_apply, MonoidHom.comp_apply, ← hu]
        exact absE_inclR u
  exact fun γ hγ => hH hγ
end GlobalTheory.EisCont
end
end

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
theorem solution : ∀ (D : D7) (T T₀ : HSp D) (r : ℕ) (d : HypDec T T₀ r), (parFlag D.sp.cm.sig T.gram d.e fun _ => 0) = stab d ∧ ratPts D.sp.cm.sig T.gram = GQ T ∧ (∀ (p : GA D T) (b : GL (Fin r) (AE D)), (GlobalTheory.AdelicU.matHom _ D.sp.cm.sig T.gram p).1 * adMat D.host.F d.e = adMat D.host.F d.e * b.1 → ∃ hp : p ∈ stab d, onX d ⟨p, hp⟩ = b) ∧ ∀ (μ : (AE D)ˣ →* Circle), IsHeckeChar D μ → ∀ (t : ℂ) (φ : GA D T → ℂ), IndLaw (absDet d) (detChar d μ) t φ → GlobalTheory.AutomorphicL2Unitary.LeftInv (leftGrp D.sp.cm.sig T.gram d.e fun _ => 0) φ := by
  exact fun _ _ _ _ d => ⟨parFlag_zero_eq_stab d, rfl, fun _ _ h => mem_stab_onX_of_mul d h,
    fun _ hμ _ _ hφ => leftInv_leftGrp_of_indLaw d hμ hφ⟩
