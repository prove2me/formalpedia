-- Prove2me | Theorems.hex_31.hex_9f.Thm_GlobalTheory_ShFam_Cell_inCell_of_mul_left
-- name    : GlobalTheory.ShFam.Cell.inCell_of_mul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:10:31.506622+00:00
-- url     : https://prove2.me/theorems/319fa962-ae5b-50d9-afc7-9d485bd57c9c
-- title:
--   Cell: in Cell of mul left
-- statement:
--   The Cell construction uses the in Cell of mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentStructureMapSpec.lean#L26-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagComponentStructureMapSpec.lean#L26-L45

import Mathlib
import Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameIn
import Definitions.hex_a1.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsLowInv
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagToroidalEigenFrame
import Definitions.hex_29.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePointFramesTriangularComponent
import Definitions.hex_23.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeFlag
import Definitions.hex_aa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCellOfLeadingMinorsStatement
import Definitions.hex_27.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentEigenframeOnAffineOpenStatement
import Definitions.hex_d8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentStructureMapSpec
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
open CategoryTheory AlgebraicGeometry Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Cell
variable {m : ℕ}

theorem GlobalTheory.ShFam.Cell.inCell_of_mul_left {K : Type} [Field K] {T M : Matrix (Fin m) (Fin m) K} {w : Equiv.Perm (Fin m)}
    {a : Above m → K} (hT : ∀ i j, i < j → T i j = 0) (hTd : ∀ i, T i i ≠ 0) (h : InCell (T * M) w a) :
    InCell M w a := by sorry
