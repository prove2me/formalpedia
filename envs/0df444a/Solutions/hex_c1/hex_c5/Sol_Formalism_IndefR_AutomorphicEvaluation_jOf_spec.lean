-- Prove2me | solution 1 for Formalism.IndefR.AutomorphicEvaluation.jOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:27:24.773787+00:00
-- url     : https://prove2.me/submissions/b77701ae-c812-4e62-a547-2b4e2b62c894

import Definitions.hex_e9.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_AutomorphicEvaluation
import Definitions.hex_5c.hex_c3.Def_Formalism_LocalToGlobal_IndefiniteReal_SEEofApply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Formalism.L2.Theta Formalism.IndefR.Mult Formalism.L2.SG.RowDict
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.AutomorphicEvaluation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S : D.what₂.Tau → SPar}
namespace Formalism.IndefR.AutomorphicEvaluation
theorem _root_.solution {M : DSModel (D.sp.Y 0) S} {μ : Measure (GA D (D.sp.Y 0))} {𝓕 : Set (GA D (D.sp.Y 0))}
    {E : Submodule ℂ (MMap M)} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {G : GoodOp X}
    {ι : GA D (D.sp.Y 0) ≃* X.B.I.GA} {c : ℝ} (h : EvalTie M μ 𝓕 E X G ι c) (T : E) :
    (((jOf h T : EEC X G) : L2X X) =ᵐ[muX X] fun x => ev M (vOf h) (T : MMap M) (ι.symm x)) ∧
      ‖((jOf h T : EEC X G) : L2X X)‖ ^ 2 = c * (ipM M μ 𝓕 (T : MMap M) (T : MMap M)).re :=
  h.choose_spec.2.choose_spec T
end Formalism.IndefR.AutomorphicEvaluation
