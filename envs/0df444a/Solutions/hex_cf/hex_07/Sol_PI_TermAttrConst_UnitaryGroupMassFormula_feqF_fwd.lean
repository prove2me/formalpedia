-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.feqF_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:56:02.489499+00:00
-- url     : https://prove2.me/submissions/21d3dac1-7af6-4bd2-9710-8dd1a783f4d2

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_e6.hex_bb.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_frame_last
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_28.hex_88.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nLamConj_holds
import Theorems.hex_ec.hex_cf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {F : LFlag S r T} {x y : LFlag S r T'} (h : DCRel Λ F x y)
    (hx : ∃ n ∈ NLam Λ F, ∀ a, n (frame F a) = frame x a) :
    ∃ n ∈ NLam Λ F, ∀ a, n (frame F a) = frame y a := by
  obtain ⟨n1, hn1, h1⟩ := hx
  obtain ⟨n, hn, m, hm, hfr, -⟩ := h
  have hTT : T' = T := by
    have e1 := isom_app hn1.1.1 (frame F (Fin.last r)) (frame F (Fin.last r))
    rw [h1, frame_last, frame_last, x.fl.z_norm, F.fl.z_norm] at e1
    exact neg_injective e1
  subst hTT
  have hc := (nLamConj_holds E S r T' Λ F x n1 hn1.1 (fun a => (h1 a).symm) m).1 hm
  refine ⟨n * m * n1, ?_, fun a => ?_⟩
  · have e : n * m * n1 = n * n1 * (n1⁻¹ * m * n1) := by group
    rw [e]
    exact nlam_mul (nlam_mul hn hn1) hc
  · rw [hfr a, ← h1 a]
    rfl
end PI.TermAttrConst.UnitaryGroupMassFormula
