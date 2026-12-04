-- Prove2me | solution 1 for P2M_GlobalTheory_TwU_LawAll_resV_C_mul__c29e6740bce4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:34:00.818414+00:00
-- url     : https://prove2.me/submissions/46baaf81-175d-486c-9b65-9767fae5afba

import Mathlib
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_2b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelThetaAdmissibleLatticesStatement
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Theorems.hex_15.hex_21.Thm_Formalism_L2_KerInert_Loc_resV_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.LawAll
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {σ R : Type} [Fintype σ] [CommRing R]
namespace GlobalTheory.TwU.LawAll
theorem _root_.solution {ι κ : Type} (f : κ → ι) (a : R) (g : MvPowerSeries ι R) :
    resV f (MvPowerSeries.C a * g) = MvPowerSeries.C a * resV f g := by
  ext n
  rw [MvPowerSeries.coeff_C_mul, Formalism.L2.KerInert.Loc.resV_coeff, Formalism.L2.KerInert.Loc.resV_coeff, MvPowerSeries.coeff_C_mul]
end GlobalTheory.TwU.LawAll
