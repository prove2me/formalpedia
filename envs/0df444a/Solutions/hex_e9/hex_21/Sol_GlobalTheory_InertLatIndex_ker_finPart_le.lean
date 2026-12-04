-- Prove2me | solution 1 for GlobalTheory.InertLatIndex.ker_finPart_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:49.256327+00:00
-- url     : https://prove2.me/submissions/d163599a-0d36-480f-9326-75a52fb3aca5

import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDeltaPsi
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexTransferAlongProjection
import Definitions.hex_0b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelfDualLatticeIndexEqLocalUnitaryIndexAtInert
import Theorems.hex_78.hex_06.Thm_GlobalTheory_LatVac_tensor_prod_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.InertLatIndex
open GlobalTheory.InertLoc Formalism.UG
namespace GlobalTheory.InertLatIndex
theorem _root_.solution {D : D7} {P : HeightOneSpectrum (𝓞 D.host.E)} {e : AE D} {σ : LP D P →+* LP D P}
    {π : AE D →+* LP D P} (hC : Chart e σ π) : RingHom.ker (finPart D) ≤ RingHom.ker π := by
  intro a ha
  rw [RingHom.mem_ker] at ha ⊢
  refine (hC.2.2.1 a).2 ?_
  refine GlobalTheory.LatVac.tensor_prod_eq_zero (F := D.host.F) (A := _) (B := _) _ ?_ ?_
  · show infPart D (e * a) = 0
    rw [map_mul, hC.1.2.2, zero_mul]
  · show finPart D (e * a) = 0
    rw [map_mul, ha, mul_zero]
end GlobalTheory.InertLatIndex
