-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.inclG_one_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:45:54.433132+00:00
-- url     : https://prove2.me/submissions/75a33d06-ea61-4f0e-813b-273341788e60

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_b2.hex_ac.Thm_GlobalTheory_TorCls_AtP_algebraMap_qr_one_bijective
import Theorems.hex_00.hex_45.Thm_GlobalTheory_TorCls_AtP_inclK_one_bijective
import Theorems.hex_99.hex_05.Thm_GlobalTheory_TorCls_AtP_glMap_bijective
import Theorems.hex_8d.hex_d2.Thm_GlobalTheory_TorCls_AtP_scalar_one_bijective
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorCls.AtP
theorem _root_.solution (G : HTGroup p) : Function.Bijective (inclG G 1) := by
  have h1 : Function.Bijective ((GeneralLinearGroup.scalar (Fin 1)).comp
      (Units.map (algebraMap ℚ_[p] (Qr p 1)).toMonoidHom)) := by
    refine (scalar_one_bijective _).comp ⟨fun a b h => Units.ext (algebraMap_qr_one_bijective.1 (congrArg Units.val h)), fun b => ?_⟩
    let f := RingEquiv.ofBijective (algebraMap ℚ_[p] (Qr p 1)) algebraMap_qr_one_bijective
    refine ⟨Units.map (f.symm : Qr p 1 →+* ℚ_[p]).toMonoidHom b, Units.ext ?_⟩
    exact f.apply_symm_apply (b : Qr p 1)
  have h2 : ∀ w, Function.Bijective (GeneralLinearGroup.map (n := Fin G.n) (inclK p (G.Fw w) 1).toRingHom) :=
    fun w => glMap_bijective _ _ (inclK_one_bijective (G.Fw w))
  refine ⟨fun a b h => ?_, fun c => ?_⟩
  · have hh := Prod.ext_iff.1 h
    refine Prod.ext (h1.1 hh.1) (funext fun w => (h2 w).1 (congrFun hh.2 w))
  · obtain ⟨a, ha⟩ := h1.2 c.1
    choose b hb using fun w => (h2 w).2 (c.2 w)
    exact ⟨(a, b), Prod.ext ha (funext hb)⟩
end GlobalTheory.TorCls.AtP
