-- Prove2me | solution 1 for GlobalTheory.T.exists_global_hermitian_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:16.881664+00:00
-- url     : https://prove2.me/submissions/a84637da-5020-4911-ade7-bb7e070c971a

import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalHermitianForm
import Mathlib
import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_f2.hex_f8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_UnitaryBaseChangeCharacters_UnitaryBaseChangeLinks_ExistsGlobalHermitianForm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_97.hex_86.Thm_GlobalTheory_RefForm_assemble
import Theorems.hex_ce.hex_b2.Thm_GlobalTheory_RefForm_cT_cT_conj
import Theorems.hex_6e.hex_d2.Thm_GlobalTheory_RefForm_cT_diag_mul_diag
import Theorems.hex_14.hex_24.Thm_GlobalTheory_RefForm_cT_mul
import Theorems.hex_ce.hex_4b.Thm_GlobalTheory_RefForm_charpoly_compMat
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_RefForm_det_cT_conj
import Theorems.hex_1b.hex_d3.Thm_GlobalTheory_RefForm_exists_model
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_RefForm_exists_refForm
import Theorems.hex_0d.hex_5b.Thm_GlobalTheory_RefForm_exists_roots_enum
import Theorems.hex_57.hex_76.Thm_GlobalTheory_RefForm_map_cT_complexConj
import Theorems.hex_37.hex_8e.Thm_GlobalTheory_RefForm_powBasis_apply
import Theorems.hex_3a.hex_8b.Thm_GlobalTheory_RefForm_trace_semiconj
import Theorems.hex_53.hex_20.Thm_GlobalTheory_RefForm_vandermonde_mul_compMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (γ₀ : GL (Fin n) E), γ₀.val.charpoly ∈ Ell E n → ∃ H₀ : Matrix (Fin n) (Fin n) E, IsHerm (IsCMField.complexConj E).toRingEquiv.toRingHom H₀ ∧ H₀.det ≠ 0 ∧ cT (IsCMField.complexConj E).toRingEquiv.toRingHom γ₀.val * H₀ * γ₀.val = H₀ ∧ (∀ τ : E →+* ℂ, ∃ Q : Matrix (Fin n) (Fin n) ℂ, Q.det ≠ 0 ∧ H₀.map τ = cT (starRingEnd ℂ) Q * Q) := by
  first | exact @GlobalTheory.RefForm.cT_mul | exact @GlobalTheory.RefForm.cT_cT_conj | exact @GlobalTheory.RefForm.det_cT_conj | exact @GlobalTheory.RefForm.cT_diag_mul_diag | exact @GlobalTheory.RefForm.assemble | exact @GlobalTheory.RefForm.exists_roots_enum | exact @GlobalTheory.RefForm.powBasis_apply | exact @GlobalTheory.RefForm.vandermonde_mul_compMat | exact @GlobalTheory.RefForm.charpoly_compMat | exact @GlobalTheory.RefForm.trace_semiconj | exact @GlobalTheory.RefForm.exists_model | exact @GlobalTheory.RefForm.map_cT_complexConj | exact @GlobalTheory.RefForm.exists_refForm | (intros; apply GlobalTheory.RefForm.exists_refForm <;> assumption)
end _root_.GlobalTheory.T
