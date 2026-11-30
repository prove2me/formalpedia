-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__gatTies_pos_74a5b0307c41
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:08:27.913807+00:00
-- url     : https://prove2.me/submissions/a1096413-f6a4-4fc2-9fbe-eecea8cc1da0

import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5f.hex_3c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatSetting
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) (h0 : ∀ u, Module.finrank ℂ (D.mem u).A.Mu0 = 0)
  (rOf : D.what₂.Word → ℕ → ℕ) (bs : D.what₂.Word → ℕ → Set ↥(D.R.Psi))
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (u w h v s) :
    D.eTau ((gatTies D h0 rOf bs).gat_pos u w h ⟨v, s⟩) =
      posPsi (served_of h) (bs u (D.what₂.places.resChar w)) ⟨v, s⟩ :=
  D.eTau.apply_symm_apply _
end Formalism.BasicNotions.Examples₂
