-- Prove2me | Theorems.hex_2f.hex_4f.Thm_GlobalTheory_ContraChar_trace_sqRep_conj
-- name    : GlobalTheory.ContraChar.trace_sqRep_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:27:16.888479+00:00
-- url     : https://prove2.me/theorems/2f4f7a7f-3bde-56a5-ab36-aa1b540af959
-- title:
--   Contra Char: trace sq Rep conj
-- statement:
--   The Contra Char construction uses the trace sq Rep conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceDualWeylModuleInvRationalPointEqConjCharAt.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceDualWeylModuleInvRationalPointEqConjCharAt.lean#L31-L37

import Definitions.hex_c6.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankWsp
import Definitions.hex_3c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SqChar
import Definitions.hex_2d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RowActCoefPolyAndUnitaryDense
import Definitions.hex_2b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCommonEigenvectorCommuting
import Definitions.hex_c6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualWeylModuleInvRationalPointEqConjCharAt
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ContraChar
open ReciprocityTheory.ChartRestriction.TR.Weyl

theorem GlobalTheory.ContraChar.trace_sqRep_conj {n : ℕ} (lam : DomWeight n) (P g : GL (Fin n) ℂ) :
    LinearMap.trace ℂ _ (GlobalTheory.Branching.sqRep ℂ n lam (P * g * P⁻¹)) =
      LinearMap.trace ℂ _ (GlobalTheory.Branching.sqRep ℂ n lam g) := by sorry
