-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.nd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:34:00.223932+00:00
-- url     : https://prove2.me/submissions/8a04b4a4-74ca-4699-b3ce-019c2096a10d

import Mathlib
import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_9d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_UnitarisableHypotheses_IsUnitarisableCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Asm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Asm
theorem _root_.solution (ψ : AddChar k Circle) {N : ℕ} (X : GRep k N) {n j : ℕ} (e : N = n + j) :
    ND ψ X j ↔ Nontrivial (derivB ψ j (X.cast e)).V := by
  constructor
  · rintro ⟨n', e', h⟩
    obtain rfl : n' = n := by omega
    exact h
  · exact fun h => ⟨n, e, h⟩
end PositivityTheory.RgUd.Prod.Asm
