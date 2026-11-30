-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.Intw.capS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:35.637685+00:00
-- url     : https://prove2.me/submissions/78b5204b-a76c-4199-af73-14343e6d8707

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
import Theorems.hex_d1.hex_b5.Thm_PositivityTheory_RgBcC_RealD_Intw_qminor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : V →ₗ[ℂ] W)
variable {π}
namespace PositivityTheory.RgBcC.RealD
namespace Intw
theorem _root_.solution {F : Fin n → Fin n → Module.End ℂ V} {G : Fin n → Fin n → Module.End ℂ W}
    (h : ∀ a b, Intw π (F a b) (G a b)) (lev : Fin n → ℕ) (j : ℕ) (u : ℂ) : Intw π (capS F lev j u) (capS G lev j u) :=
  Intw.qminor h _ _ _
end Intw
end PositivityTheory.RgBcC.RealD
