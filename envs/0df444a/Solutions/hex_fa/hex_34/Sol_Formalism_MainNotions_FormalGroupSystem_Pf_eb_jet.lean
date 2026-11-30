-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.eb_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:44.805328+00:00
-- url     : https://prove2.me/submissions/32cb2071-6b08-497b-b2e6-e69291308360

import Definitions.hex_2b.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
import Definitions.hex_ab.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbBrJet
import Theorems.hex_03.hex_e9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_poly
import Theorems.hex_01.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_J_map
import Theorems.hex_01.hex_17.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_J_rename
import Theorems.hex_08.hex_f7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_applyD
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_eb_eps_inj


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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (v : X.Pl) (j : ℕ) (K' : Type) [Field K'] (F : MvPowerSeries (X.ZA j) K') (I : X.ColCh j) :
    applyD (X.PIv j I v) F = MvPolynomial.rename (eb_phi X v j)
      (Formalism.DworkPowerSeriesWeights.frameJet (ea_colN X v j) (ea_hts X v j) (ea_hp X v j) (ea_Ic X v j I) (resV (ea_eps X v j) F)) := by
  rw [eb_applyD, eb_poly, eb_J_rename _ (eb_eps_inj X v j), eb_J_map]
  rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
