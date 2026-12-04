-- Prove2me | Theorems.hex_3a.hex_2a.Thm_GlobalTheory_ParHeckeTarget_inSupp_mul_iff
-- name    : GlobalTheory.ParHeckeTarget.inSupp_mul_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:55.499577+00:00
-- url     : https://prove2.me/theorems/3a2aad72-1dee-5a90-8d1e-158fc4ffd270
-- title:
--   Par Hecke Target: in Supp mul iff
-- statement:
--   The Par Hecke Target construction uses the in Supp mul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardFilterParahoricCosetsEqSchurCount.lean#L69-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CardFilterParahoricCosetsEqSchurCount.lean#L69-L102

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Definitions.hex_65.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterParahoricCosetsEqSchurCount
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

theorem GlobalTheory.ParHeckeTarget.inSupp_mul_iff {x : Matrix (A ⊕ D') (A ⊕ D) k} (hx : InSupp x) (V : Matrix (A ⊕ D') (A ⊕ D') k)
    (h11 : IsIntM V.toBlocks₁₁) (hd : valuation k V.toBlocks₁₁.det = 1) (h12 : IsIntM V.toBlocks₁₂) :
    InSupp (V * fromBlocks x.toBlocks₁₁ x.toBlocks₁₂ 0 (schur x)) ↔
      (∀ i l, valuation k (V.toBlocks₂₁ i l) < 1) ∧ IsIntM (V.toBlocks₂₂ * schur x) := by sorry
