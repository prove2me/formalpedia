-- Prove2me | solution 1 for GlobalTheory.HTW.Rec.v_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:37:21.943611+00:00
-- url     : https://prove2.me/submissions/bb9328c0-d17c-4364-84d0-fbddf65e4a92

import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_90.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineAtPlaces
import Definitions.hex_46.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsNotThickEmbedding
import Definitions.hex_de.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FloorSizeBoundsAtThickEmbedding
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualJumpsWithoutBlockNodupParameters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
variable {R : Ranks} (P : HCParam R)
namespace GlobalTheory.HTW.Rec
theorem _root_.solution (a : ℕ) : ∀ (n : ℕ) (h : a + n + 1 < R.k - 1),
    P.v ⟨a + n + 1, h⟩ < P.v ⟨a, by omega⟩
  | 0, h => (P.u_gt_v ⟨a + 1, h⟩).trans (P.v_gt_u ⟨a, by omega⟩)
  | n + 1, h => by
    have h1 := solution a n (by omega)
    have h2 : P.v ⟨a + (n + 1) + 1, h⟩ < P.v ⟨a + n + 1, by omega⟩ :=
      (P.u_gt_v ⟨a + (n + 1) + 1, h⟩).trans (P.v_gt_u ⟨a + n + 1, by omega⟩)
    exact h2.trans h1
end GlobalTheory.HTW.Rec
