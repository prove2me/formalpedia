-- Prove2me | Theorems.hex_3a.hex_f8.Thm_GlobalTheory_TestLat_Compare_slopeE_eq
-- name    : GlobalTheory.TestLat.Compare.slopeE_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:08:32.124792+00:00
-- url     : https://prove2.me/theorems/3af8e7e0-1ef4-55ff-a3c6-4f9d99fd7699
-- title:
--   Compare: slope E eq
-- statement:
--   The Compare construction uses the slope E eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MinkowskiBoundComapLattice.lean#L116-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MinkowskiBoundComapLattice.lean#L116-L118

import Mathlib
import Definitions.hex_70.hex_bc.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_SlopeE
import Definitions.hex_e6.hex_7d.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SpreadComposition
import Definitions.hex_b0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumPairingGramMatrixValuesAndDefinite
import Definitions.hex_cc.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthogonalSumCoefficientLatticeIsLatticeAndDual
import Definitions.hex_4a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualLatticeIsLatticeAndHermitianDual
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.TestLat GlobalTheory.TestLat.Compare

theorem GlobalTheory.TestLat.Compare.slopeE_eq : SlopeE = Under fun _ _ _ _ _ _ _ _ _ _ emb _ lam R J _ L _ e X =>
    WeylClause emb lam R J L e X ∧ NablaClause emb lam R J L e X ∧
      WeylClauseDual emb lam R J L e X ∧ NablaClauseDual emb lam R J L e X := by sorry
