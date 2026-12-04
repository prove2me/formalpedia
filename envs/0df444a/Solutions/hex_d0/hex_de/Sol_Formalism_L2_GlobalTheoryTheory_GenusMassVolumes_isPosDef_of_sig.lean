-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.isPosDef_of_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:12:44.998431+00:00
-- url     : https://prove2.me/submissions/42816bcc-8d2c-44ba-bd27-67230dbaf7fc

import Definitions.hex_e5.hex_ac.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJClassFin
import Definitions.hex_f4.hex_01.Def_Formalism_PeriodIntegrals_UJClassMassAlt
import Definitions.hex_49.hex_ce.Def_Formalism_PeriodIntegrals_MassRankOne
import Definitions.hex_53.hex_38.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteDimensionalOfOrtho
import Definitions.hex_7a.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassZero
import Definitions.hex_9a.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassSteps
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassItems
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_40.hex_91.Thm_Formalism_BasicNotions_HSpace_form_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution (D : D7) (W : HSpace D.host.E) (hW : W.SigOK) (hsig : ∀ τ, W.sig τ = (W.rank, 0)) :
    PI.MassRankOne.IsPosDef W.hT := by
  intro τ x hx
  obtain ⟨c, hc, e⟩ := W.form_pos hW τ (D.sp.cm.cmUnram.2.1 τ) (hsig τ) x hx
  rw [e, Complex.ofReal_re]
  exact hc
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
