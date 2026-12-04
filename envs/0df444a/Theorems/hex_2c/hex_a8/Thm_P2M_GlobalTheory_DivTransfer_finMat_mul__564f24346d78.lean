-- Prove2me | Theorems.hex_2c.hex_a8.Thm_P2M_GlobalTheory_DivTransfer_finMat_mul__564f24346d78
-- name    : P2M_GlobalTheory_DivTransfer_finMat_mul__564f24346d78
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:32.64357+00:00
-- url     : https://prove2.me/theorems/2ca8ec24-3d75-5ac6-be64-481bbab5c936
-- title:
--   P2 M Global Theory Div Transfer fin Mat mul  564f24346d78: P2 M Global Theory Div Transfer fin Mat mul  564f24346d78
-- statement:
--   The P2 M Global Theory Div Transfer fin Mat mul  564f24346d78 construction uses the P2 M Global Theory Div Transfer fin Mat mul  564f24346d78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L241-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivAtSelfDualLatticeIffHasElementaryDivisors.lean#L241-L244

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_DivTransfer_finMat_mul__564f24346d78 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (g h : HA (AF F) σ J) :
    finMat σ J (g * h) = finMat σ J g * finMat σ J h := by sorry

alias «GlobalTheory».«DivTransfer».«finMat_mul'» := P2M_GlobalTheory_DivTransfer_finMat_mul__564f24346d78
