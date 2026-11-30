-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.dv_map_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:52:10.869948+00:00
-- url     : https://prove2.me/submissions/f3547a51-bdcd-453f-a30e-c1365bf6ca7e

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (d : ι → ℕ)
    (G : MvPolynomial (ι × Fin n) R) (hG : G ∈ Pol R n d) : MvPolynomial.map f G ∈ Pol R' n d := by
  unfold Pol at *
  rw [mem_restrictSupport_iff] at *
  exact fun m hm => hG (Finset.mem_coe.2 (MvPolynomial.support_map_subset f G (Finset.mem_coe.1 hm)))
end Formalism.MainNotions.G.symbolGeneratorData
