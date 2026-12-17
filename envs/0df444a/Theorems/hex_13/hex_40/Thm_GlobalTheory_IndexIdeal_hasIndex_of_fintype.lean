-- Prove2me | Theorems.hex_13.hex_40.Thm_GlobalTheory_IndexIdeal_hasIndex_of_fintype
-- name    : GlobalTheory.IndexIdeal.hasIndex_of_fintype
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:19:29.083298+00:00
-- url     : https://prove2.me/theorems/13401466-ed56-5808-bad7-b3856d6ed504
-- title:
--   Index Ideal: has Index of fintype
-- statement:
--   The Index Ideal construction uses the has Index of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisLatTQuotPure.lean#L31-L41

import Mathlib
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Definitions.hex_b5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociatesStatement
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecompositionStatement
import Definitions.hex_b9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLiftStatement
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisLatTQuotPure
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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

theorem GlobalTheory.IndexIdeal.hasIndex_of_fintype {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : Fintype.card κ = n) {w : κ → U}
    (g : Matrix κ κ O) (hw : LinearIndependent C w) (hg : g.det ≠ 0) :
    HasIndex C n (Submodule.span O (Set.range w)) (Submodule.span O (Set.range fun i => ∑ j, g i j • w j))
      (Ideal.span {g.det}) := by sorry
