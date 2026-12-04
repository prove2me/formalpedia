-- Prove2me | Theorems.hex_2c.hex_a4.Thm_GlobalTheory_ParHeckeTarget_key_mem
-- name    : GlobalTheory.ParHeckeTarget.key_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:42:01.248387+00:00
-- url     : https://prove2.me/theorems/2ca4c9a0-df30-5b40-ab3f-fbe08564df1c
-- title:
--   Par Hecke Target: key mem
-- statement:
--   The Par Hecke Target construction uses the key mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardFilterParahoricCosetsEqSchurCount.lean#L104-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardFilterParahoricCosetsEqSchurCount.lean#L104-L126

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Definitions.hex_65.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterParahoricCosetsEqSchurCount
import Theorems.hex_62.hex_c2.Thm_GlobalTheory_ParHeckeSource_key_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeTarget
open GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k]
variable [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D D' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] [Fintype D'] [DecidableEq D']

theorem GlobalTheory.ParHeckeTarget.key_mem {Y : GL (A ⊕ D') k} (hY : Y ∈ parahoric k A D') {E T : GL D' k} (hE : E ∈ KO k D')
    (hEY : E.val = Y.val.toBlocks₂₂) (hT : IsIntM T.val)
    (hl : ∀ i l, valuation k (((T⁻¹).val * Y.val.toBlocks₂₁) i l) < 1) :
    dg A T⁻¹ * Y * dg A (E⁻¹ * T) ∈ parahoric k A D' := by sorry
