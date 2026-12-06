-- Prove2me | solution 2 for P2M_Formalism_IndefR_Eqv_KerDiag_rep_one__8f883818cedd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:42:06.394087+00:00
-- url     : https://prove2.me/submissions/dbc14bcb-d1ca-4249-8f93-1310e2761b34

import Definitions.hex_3f.hex_9e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_VanishTranslates
import Definitions.hex_c6.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ApproxId
import Definitions.hex_27.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_DensLow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix Topology Filter
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.SchurOrthogonalityAlt
open scoped InnerProductSpace ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.KerDiag
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
namespace Formalism.IndefR.Eqv.KerDiag
theorem _root_.solution : M.rep τ 1 = 1 := by
  show M.σ τ (M.fr τ * 1 * (M.fr τ)⁻¹) = 1
  rw [Matrix.mul_one, fr_mul_inv]
  exact (M.ds τ).2.2.1.1.1
end Formalism.IndefR.Eqv.KerDiag
