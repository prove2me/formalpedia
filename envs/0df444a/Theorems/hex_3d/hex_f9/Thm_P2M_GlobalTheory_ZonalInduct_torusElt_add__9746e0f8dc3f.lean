-- Prove2me | Theorems.hex_3d.hex_f9.Thm_P2M_GlobalTheory_ZonalInduct_torusElt_add__9746e0f8dc3f
-- name    : P2M_GlobalTheory_ZonalInduct_torusElt_add__9746e0f8dc3f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:12:16.966568+00:00
-- url     : https://prove2.me/theorems/3df96dd1-fe16-4f54-87e0-af99842cbee4
-- title:
--   P2 M Global Theory Zonal Induct torus Elt add  9746e0f8dc3f: P2 M Global Theory Zonal Induct torus Elt add  9746e0f8dc3f
-- statement:
--   The P2 M Global Theory Zonal Induct torus Elt add  9746e0f8dc3f construction uses the P2 M Global Theory Zonal Induct torus Elt add  9746e0f8dc3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceOrder.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CartanDecompositionDominanceOrder.lean#L68-L72

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_d4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PosIffLtCard
import Definitions.hex_fa.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CartanDecompositionDominanceOrder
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
open GlobalTheory GlobalTheory.ZonalInduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ZonalInduct_torusElt_add__9746e0f8dc3f {N : ℕ} (ϖ : kˣ) (a b : Fin N → ℤ) :
    torusElt k (Fin N) ϖ (a + b) = torusElt k (Fin N) ϖ a * torusElt k (Fin N) ϖ b := by sorry

alias «GlobalTheory».«ZonalInduct».«torusElt_add'» := P2M_GlobalTheory_ZonalInduct_torusElt_add__9746e0f8dc3f
