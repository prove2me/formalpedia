-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.realLat_datStd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:40:29.411424+00:00
-- url     : https://prove2.me/submissions/defad11f-473a-43ec-9fe1-2aa34a1787fa

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_dc.hex_b6.Thm_Formalism_MainNotions_N_KLat_contAction_repV
import Theorems.hex_b3.hex_7c.Thm_Formalism_MainNotions_N_KLat_t2Space_fractionRing_of_padicCoeff
import Theorems.hex_6b.hex_99.Thm_Formalism_MainNotions_N_KLat_latT_fg
import Theorems.hex_6a.hex_6e.Thm_Formalism_MainNotions_N_KLat_latT_span
import Theorems.hex_7e.hex_c2.Thm_Formalism_MainNotions_N_KLat_perf_pairStd
import Theorems.hex_e8.hex_ac.Thm_Formalism_MainNotions_N_KLat_latT_open
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [TopologicalSpace (FractionRing O)]
  [IsTopologicalAddGroup (FractionRing O)] [ContinuousSMul O (FractionRing O)]
  {n : Type} [Fintype n] [DecidableEq n] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution (ℓ : ℕ) (hO : PadicCoeff ℓ O) (hF : FracTop O) (hK : ContinuousMul (FractionRing O))
    (ε : Γ →* Oˣ) (M : Γ →* Matrix n n O) (hε : Continuous fun g => ((ε g : Oˣ) : O))
    (hM : ∀ a b, Continuous fun g => M g⁻¹ b a) (hM' : ∀ a b, Continuous fun g => M g a b) :
    RealLat (datStd hK ε M hε hM) where
  lat := ⟨latT_fg, latT_span⟩
  perf := perf_pairStd
  contT := contAction_repV M hM'
  openT := latT_open hF
  t2 := by haveI := t2Space_fractionRing_of_padicCoeff ℓ hO hF; infer_instance
  t2' := by haveI := t2Space_fractionRing_of_padicCoeff ℓ hO hF; infer_instance
  cs := by haveI := hK; infer_instance
  cs' := by haveI := hK; infer_instance
end Formalism.MainNotions.N.KLat
