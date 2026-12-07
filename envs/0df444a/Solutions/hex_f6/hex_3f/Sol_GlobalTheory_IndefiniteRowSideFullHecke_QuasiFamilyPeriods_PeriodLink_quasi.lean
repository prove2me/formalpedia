-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods.PeriodLink.quasi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:17:16.464649+00:00
-- url     : https://prove2.me/submissions/170bbb94-da84-43a0-b163-91b944d0e8c7

import Mathlib
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_cd.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_QuasiFamilyPeriods
import Theorems.hex_3a.hex_6c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_QuasiFamilyPeriods_isQuasiFam_of_isThetaFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ}
  {L' : HSp D} {ζ' : Fin L'.rank → D.host.E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods
namespace PeriodLink
theorem _root_.solution (H : PeriodLink D) : PeriodLinkQuasi D := fun ψ ρ B J s L' ζ' hL l =>
  ⟨(H ψ ρ B J s L' ζ' hL l).1, fun φ hφ Ξ hΞ =>
    ⟨isQuasiFam_of_isThetaFam ((H ψ ρ B J s L' ζ' hL l).2 φ hφ Ξ hΞ).1, ((H ψ ρ B J s L' ζ' hL l).2 φ hφ Ξ hΞ).2⟩⟩
end PeriodLink
end GlobalTheory.IndefiniteRowSideFullHecke.QuasiFamilyPeriods
