-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.germCompOne_assoc_of_constantCoeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:07:39.390605+00:00
-- url     : https://prove2.me/submissions/b9a64d05-ce55-45a9-81f6-38891c9e284c

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Theorems.hex_b9.hex_46.Thm_PositivityTheory_HtPt_Ca_cechDeRhamTotalCocyclesOne
import Theorems.hex_8a.hex_38.Thm_PositivityTheory_HtPt_Ca_evalPoints_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution {n : ℕ} (φ : Pt R 1 d) {ψ : Pt R 1 d} (hψ : Z ψ) {a : Pt R n d} (ha : Z a) :
    comp1 (comp1 φ ψ) a = comp1 φ (comp1 ψ a) :=
  evalPoints_comp (cechDeRhamTotalCocyclesOne ha) φ hψ
end PositivityTheory.HtPt.Ca
