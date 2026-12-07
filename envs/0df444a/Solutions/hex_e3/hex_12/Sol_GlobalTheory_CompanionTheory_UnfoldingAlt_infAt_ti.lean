-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.infAt_ti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:27.672357+00:00
-- url     : https://prove2.me/submissions/43dcf5ec-21a6-4033-99d6-a273a0a79646

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt
namespace GlobalTheory.CompanionTheory.UnfoldingAlt
theorem _root_.solution {K : Type*} [Field K] [NumberField K] {n : ℕ} (w : InfinitePlace K)
    (g : AdelicGLn.AdelicGL K n) : infAt w (ti g) = ti (infAt w g) := by
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  change ((((g⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) b a)).1 w =
    (((infAt w g)⁻¹ : GL (Fin n) w.Completion) : Matrix (Fin n) (Fin n) w.Completion) b a
  rw [← Reduction.infAt_inv]
  rfl
end GlobalTheory.CompanionTheory.UnfoldingAlt
