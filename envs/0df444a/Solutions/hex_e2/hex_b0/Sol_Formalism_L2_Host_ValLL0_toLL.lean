-- Prove2me | solution 1 for Formalism.L2.Host.ValLL0.toLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:35:54.766153+00:00
-- url     : https://prove2.me/submissions/973ec74f-82f6-4f8c-8b2c-c98a8d47f209

import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Theorems.hex_91.hex_33.Thm_Formalism_L2_Host_HChar_ValuesIn_ofLL0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.L2.Host
namespace ValLL0
theorem _root_.solution {D : D7} {C : CharFrame D} (h : ValLL0 D C) : ValLL D C := by
  exact ⟨fun j => HChar.ValuesIn.ofLL0 (h.mu0 j), HChar.ValuesIn.ofLL0 h.eta,
    HChar.ValuesIn.ofLL0 h.chiPsi, HChar.ValuesIn.ofLL0 h.del, HChar.ValuesIn.ofLL0 h.del'⟩
end ValLL0
end Formalism.L2.Host
