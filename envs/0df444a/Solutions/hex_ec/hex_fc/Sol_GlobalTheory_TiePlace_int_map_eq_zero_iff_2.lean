-- Prove2me | solution 2 for GlobalTheory.TiePlace.int_map_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:16.434547+00:00
-- url     : https://prove2.me/submissions/52b5c969-3947-4603-a391-d08ff2678298

import Mathlib
import Definitions.hex_c6.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieIwLevTieOf
import Definitions.hex_c1.hex_39.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_FullTiedCBase
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_2f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdentificationPlaceEqInducedRealPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TiePlace
namespace GlobalTheory.TiePlace
theorem _root_.solution {F E L : Type} [Field F] [Field E] [Field L] (g : F →+* E) (f : E →+* L)
    (x : 𝓞 F) : f (g (x : F)) = 0 ↔ x = 0 := by
  rw [map_eq_zero_iff f f.injective, map_eq_zero_iff g g.injective]
  exact RingOfIntegers.coe_eq_zero_iff
end GlobalTheory.TiePlace
