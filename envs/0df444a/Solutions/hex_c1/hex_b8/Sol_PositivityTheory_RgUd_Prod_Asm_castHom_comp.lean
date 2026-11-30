-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Asm.castHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:56.370592+00:00
-- url     : https://prove2.me/submissions/7c3b8305-8f39-4308-9fb7-0851d1d172bf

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
theorem _root_.solution {a b : ℕ} (e : a = b) {X Y Z : GRep k a} (f : X.ρ.IntertwiningMap Y.ρ)
    (g : Y.ρ.IntertwiningMap Z.ρ) (f' : X.ρ.IntertwiningMap Z.ρ) (h : ∀ v, f' v = g (f v)) :
    ∀ v, castHom e f' v = castHom e g (castHom e f v) := by
  subst e; exact h
end PositivityTheory.RgUd.Prod.Asm
