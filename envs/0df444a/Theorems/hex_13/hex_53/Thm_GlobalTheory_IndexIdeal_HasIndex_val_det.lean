-- Prove2me | Theorems.hex_13.hex_53.Thm_GlobalTheory_IndexIdeal_HasIndex_val_det
-- name    : GlobalTheory.IndexIdeal.HasIndex.val_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:50:52.54917+00:00
-- url     : https://prove2.me/theorems/1353ea3c-e0ac-5731-987d-3988c78b1498
-- title:
--   Has Index: val det
-- statement:
--   The Has Index construction uses the val det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L88-L95

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_ZH_MinorBundle_val_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.IndexIdeal
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U]

theorem GlobalTheory.IndexIdeal.HasIndex.val_det {v : Valuation C ℝ≥0} (hv : v.Integers O) {n : ℕ} {L L' : Submodule O U} {d : O}
    (h : HasIndex C n L L' (Ideal.span {d})) {x x' : Fin n → U} (hL : Submodule.span O (Set.range x) = L)
    (hL' : Submodule.span O (Set.range x') = L') {a : Matrix (Fin n) (Fin n) C} (ha : ∀ i, x' i = ∑ j, a i j • x j) :
    v a.det = v (algebraMap O C d) := by sorry
