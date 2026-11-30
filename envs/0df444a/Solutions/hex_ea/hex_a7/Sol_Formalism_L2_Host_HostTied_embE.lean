-- Prove2me | solution 1 for Formalism.L2.Host.HostTied.embE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:26:43.45919+00:00
-- url     : https://prove2.me/submissions/2d216363-ef5b-421b-8a52-5cad0f6b9fa5

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_19.hex_51.Def_Formalism_LocalRingCardinality_DataNChoice
import Definitions.hex_5e.hex_24.Def_Formalism_LocalToGlobal_UnitaryNorms_AdjoinCycZeta
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism.L2.Host.HostTied
variable {D : D7} (T : HostTied D)
namespace Formalism.L2.Host.HostTied
theorem _root_.solution (x : D.host.E) : T.jLL (D.embE x) = T.fr.j x := by
  apply T.fr.ι.injective
  rw [T.embLL, T.fr.phi0, ← D.embE_φ₀]; rfl
end Formalism.L2.Host.HostTied
