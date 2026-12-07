-- Prove2me | solution 1 for GlobalTheory.JacRel.mem_twKer_of_polyAt_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:18:53.711996+00:00
-- url     : https://prove2.me/submissions/a54f81e5-764e-47f6-a216-84217db601d0

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_27.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTermStatement
import Definitions.hex_2d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalComponentConstantTerm
import Definitions.hex_c6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicSubScalarMul
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LanglandsLemmaUnitaryLocal
import Theorems.hex_b0.hex_66.Thm_GlobalTheory_JacRel_polyAt_jac_mk
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.JacRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  {n : Type} [Fintype n] [DecidableEq n] {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.JacRel
theorem _root_.solution (e : (Σ a, m a) ≃ n) (π : Representation ℂ (GL n k) V) (s : Levi k m) (L : List ℂ)
    (hL : ∀ w, polyAt (jac e π s) L w = 0) (v : V) :
    polyAt (π (leviEmb k e s)) (L.map fun c => c * (deltaHalf k m s : ℂ)) v ∈ twKer π (unipRad k e) 1 := by
  have h := hL (Submodule.Quotient.mk v)
  rw [polyAt_jac_mk, smul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (pow_ne_zero _ (inv_ne_zero (Units.ne_zero _)))
  · exact (Submodule.Quotient.mk_eq_zero _).1 h
end GlobalTheory.JacRel
