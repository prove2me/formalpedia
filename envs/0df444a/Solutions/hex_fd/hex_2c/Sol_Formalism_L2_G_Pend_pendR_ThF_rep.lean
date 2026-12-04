-- Prove2me | solution 1 for Formalism.L2.G.Pend.pendR_ThF_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:43:30.01368+00:00
-- url     : https://prove2.me/submissions/eefa4e9a-f1d6-4807-b7ff-5da6df7a5c43

import Definitions.hex_76.hex_c7.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DelEquiv
import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Theorems.hex_4d.hex_2d.Thm_Formalism_L2_G_Pend_thGeo_rep
import Theorems.hex_16.hex_72.Thm_Formalism_L2_G_Pend_thFN_rep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable [IsFractionRing X.G.O X.G.Kf] (E : CEmb X.G)
    (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (hst : FinStab X.Lv)
    (be : MvPowerSeries (Fin 2) (_root_.Formalism.L2.G.Pend.K0 p))
    (Th0 : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p])
namespace Formalism.L2.G.Pend
theorem _root_.solution (ThR : ∀ j, X.Lt j → X.Lt (j + 1) → MvPowerSeries (X.ZA j) ℂ_[p]) :
    letI := wittFractionAlgebraCp p
    letI := algKfC E
    StabGeo X ℂ_[p] hfin ThR → KapStab X ℂ_[p] → ∀ j (La : X.Lt j) (La' : X.Lt (j + 1)), La ∈ repOf X.Lv hfin j →
      (pendR X E hfin hst be ThR).ThF j La La' = ThR j La La' := by
  let _ := wittFractionAlgebraCp p
  let _ := algKfC E
  rintro hS hK j ⟨c, L0⟩ La' h0
  show thFN X ℂ_[p] hfin (thGeo X ℂ_[p] hfin ThR) j (c, L0) La' = _
  rw [thFN_rep X E hfin _ hK j (c, L0) La' h0, thGeo_rep X ℂ_[p] hfin ThR hS j c L0 La' h0]
end Formalism.L2.G.Pend
