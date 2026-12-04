-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib2.psi_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:47:22.180473+00:00
-- url     : https://prove2.me/submissions/b1b4abe0-49fc-44e1-a418-4c6cf64ba839

import Definitions.hex_28.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousOnZpart
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Definitions.hex_2d.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiBiUnion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.TP.Nil.Fib2
theorem _root_.solution {A : Set (Matrix (Fin n) (Fin n) k)} {h : Sp k n → ℂ} {p : Sp k n} (hp : p.1 ∈ CC Z) :
    psi Z A h p = A.indicator 1 (zpart Z p.1) * h (p.1 - zpart Z p.1, p.2) := by
  unfold psi
  exact Set.indicator_of_mem (s := {q : Sp k n | q.1 ∈ CC Z}) hp _
end PositivityTheory.RgUd.TP.Nil.Fib2
