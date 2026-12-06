-- Prove2me | solution 2 for GlobalTheory.T.almost_norm_class_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:36.806028+00:00
-- url     : https://prove2.me/submissions/0b318116-f65a-4fa5-b7ec-720e07098432

import Mathlib
import Definitions.hex_15.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCount
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_3a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostNormClassCountStatement
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d8.hex_68.Thm_GlobalTheory_QuadSymbol_SignCount_card_classes_mul_two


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L], NumberField.IsTotallyReal K → NumberField.IsTotallyComplex L → ∀ x : GlobalTheory.QuadSymbol.FinFam K, GlobalTheory.QuadSymbol.AlmostNorm K L x → Nat.card {q : Kˣ ⧸ GlobalTheory.QuadSymbol.globalNorms K L // ∃ t : Kˣ, q = QuotientGroup.mk t ∧ ∀ u, x u / GlobalTheory.QuadSymbol.finDiag K t u ∈ GlobalTheory.QuadSymbol.normGroup K L (u.adicCompletion K)} * 2 = 2 ^ Fintype.card (InfinitePlace K) := by
  first | exact @GlobalTheory.QuadSymbol.SignCount.card_classes_mul_two | exact GlobalTheory.QuadSymbol.SignCount.card_classes_mul_two | (intros; apply GlobalTheory.QuadSymbol.SignCount.card_classes_mul_two <;> assumption)
end _root_.GlobalTheory.T
