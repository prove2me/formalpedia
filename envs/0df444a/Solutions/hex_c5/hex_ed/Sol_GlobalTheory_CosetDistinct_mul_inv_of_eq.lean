-- Prove2me | solution 1 for GlobalTheory.CosetDistinct.mul_inv_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:09.319525+00:00
-- url     : https://prove2.me/submissions/6af81a0e-b855-48d8-af22-e4e7b59f2c4e

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_61.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerUnipotentBlockDiagCosetsDistinct
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
noncomputable section
open GlobalTheory GlobalTheory.CosetDistinct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
local notation "E" m => emb₂ k (Equiv.refl (A ⊕ D)) (1, m)
namespace GlobalTheory.CosetDistinct
theorem _root_.solution {G : Type*} [Group G] {x a w b : G} (h : x = a * w * b) : x * b⁻¹ = a * w := by
  subst h; group
end GlobalTheory.CosetDistinct
