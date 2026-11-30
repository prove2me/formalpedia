-- Prove2me | solution 1 for P2M_GlobalTheory_VDiv_VarpiDivModule___algebraMap_dc4da8ed67d1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:37.723963+00:00
-- url     : https://prove2.me/submissions/eef3e17f-c26a-4fed-955f-2e8464e42c35

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_6e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DieuUnifDiagNotSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Module Matrix
open GlobalTheory GlobalTheory.VDiv
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (S : Type) [CommRing S] [Algebra O S]
open GlobalTheory.VDiv.VarpiDivModule
variable {p O S}
namespace GlobalTheory.VDiv.VarpiDivModule
theorem _root_.solution [Algebra ℤ_[p] O] (H : VarpiDivModule p O S) (a : ℤ_[p]) :
    H.ι (algebraMap ℤ_[p] O a) = algebraMap ℤ_[p] (End H.G) a :=
  H.ι.map_algebraMap a
end GlobalTheory.VDiv.VarpiDivModule
