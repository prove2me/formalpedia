-- Prove2me | solution 1 for CVQKD.VirtualSymmetry.eveBra_outputIsometry
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:25:35.775388+00:00
-- url     : https://prove2.me/submissions/0b9ef8c5-9135-403b-91f7-99e301d594ca

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

noncomputable section

/-! The actual physical flagged attack has exactly the rotated-record
classical density field. All Eve operators and both honest records survive. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open CVQKD
open CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem solution {M : Type*} (x : Space M) (V : E →ₗᵢ[ℂ] F) :
    eveBra x ∘L (eveOutputIsometry V).toContinuousLinearMap =
      V.toContinuousLinearMap ∘L eveBra x := by
  ext ψ : 1
  apply ext_inner_left ℂ
  intro f
  have hc : eveCoordinate f (eveOutputIsometry V ψ) =
      eveCoordinate (V.toContinuousLinearMap.adjoint f) ψ := by
    apply lp.ext
    funext d
    exact (adjoint_inner_left V.toContinuousLinearMap (ψ d) f).symm
  change inner ℂ f (eveBra x (eveOutputIsometry V ψ)) =
    inner ℂ f (V.toContinuousLinearMap (eveBra x ψ))
  rw [inner_eveBra, hc, ← inner_eveBra, adjoint_inner_left]
