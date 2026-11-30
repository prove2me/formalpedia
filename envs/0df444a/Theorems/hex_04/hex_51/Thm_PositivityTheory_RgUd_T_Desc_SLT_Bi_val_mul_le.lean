-- Prove2me | Theorems.hex_04.hex_51.Thm_PositivityTheory_RgUd_T_Desc_SLT_Bi_val_mul_le
-- name    : PositivityTheory.RgUd.T.Desc.SLT.Bi.val_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:13:37.848581+00:00
-- url     : https://prove2.me/theorems/0451fc31-fc24-57af-89a1-f64c8a4f5f19
-- title:
--   Bi: val mul le
-- statement:
--   The Bi construction uses the val mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/OpenSlices/LatticeIndices/ValuationPiNeZero.lean#L63-L69

import Definitions.hex_b0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_OpenSlice
import Definitions.hex_d2.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_OpenSlices_LatticeIndices_ValuationPiNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GroundTheory.Automorphic ValuativeRel
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLT PositivityTheory.RgUd.T.Desc.SLT.Bi
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc.SLF PositivityTheory.RgUd.T.Desc.SLT
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.SLT.Bi.val_mul_le {A B : Matrix (Fin n) (Fin n) k} {α β : ValueGroupWithZero k}
    (hA : ∀ i j, valuation k (A i j) ≤ α) (hB : ∀ i j, valuation k (B i j) ≤ β) (i j : Fin n) :
    valuation k ((A * B) i j) ≤ α * β := by sorry
