-- Prove2me | Theorems.hex_2d.hex_68.Thm_P2M_GlobalTheory_FlipAdm_toCols__mul_fromBlocks_669cd32b8769
-- name    : P2M_GlobalTheory_FlipAdm_toCols__mul_fromBlocks_669cd32b8769
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:52:25.640268+00:00
-- url     : https://prove2.me/theorems/2d68f7e1-d3dc-5f80-ae2d-f38923191517
-- title:
--   P2 M Global Theory Flip Adm to Cols  mul from Blocks 669cd32b8769: P2 M Global Theory Flip Adm to Cols  mul from Blocks 669cd32b8769
-- statement:
--   The P2 M Global Theory Flip Adm to Cols  mul from Blocks 669cd32b8769 construction uses the P2 M Global Theory Flip Adm to Cols  mul from Blocks 669cd32b8769 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitThetaGridIsAdmissibleFlipTensor.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SplitThetaGridIsAdmissibleFlipTensor.lean#L66-L68

import Mathlib
import Definitions.hex_6e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ValuationGdetKapAt
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SquareFlipEquivariantBlockDiagonalColumnSubstituStatement
import Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SquareFlipRowsIntegralGLInvariantStatement
import Definitions.hex_87.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlipGridPathAtSquareSplitStatement
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSplitThetaGridPathFlipGridPathAtSquareStatement
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridPathAvoidsOppositeCornerStatement
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGridPathInnerVerticesFlipGridPathAtSquareStatement
import Definitions.hex_a3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensor
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopLevelInv
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FlipAdm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k]
  [BorelSpace k]
variable {G : Grid k}

theorem P2M_GlobalTheory_FlipAdm_toCols__mul_fromBlocks_669cd32b8769 {m n o : Type} [Fintype n] [Fintype o] (Z : Matrix m (n ⊕ o) k) (A : Matrix n n k)
    (D : Matrix o o k) : (Z * fromBlocks A 0 0 D).toCols₁ = Z.toCols₁ * A := by sorry

alias «GlobalTheory».«FlipAdm».«toCols₁_mul_fromBlocks» := P2M_GlobalTheory_FlipAdm_toCols__mul_fromBlocks_669cd32b8769
