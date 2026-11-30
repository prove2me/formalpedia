-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.sx_unrOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:14.735333+00:00
-- url     : https://prove2.me/submissions/aaf0d695-9101-48c6-bda8-e70f28b2078a

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Theorems.hex_eb.hex_e5.Thm_Formalism_InvariantFactorPaths_G7_WModel_abv_value
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_norm_p
import Theorems.hex_18.hex_df.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_sx_sig_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h2 : 2 < p) : UnrOK (K0 p) p (sigK p).toRingHom :=
  ⟨hp.out, h2, sx_norm_p p, Formalism.InvariantFactorPaths.G7.WModel.abv_value p, sx_sig_frob p⟩
end Formalism.MainNotions.FormalGroupSystem.Pf
