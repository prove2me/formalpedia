-- Prove2me | solution 1 for GlobalTheory.SplitIdemDict.sigR_compFin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:04:38.669491+00:00
-- url     : https://prove2.me/submissions/0621163f-b4de-4701-96c8-50e95093a96d

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitIdemDict
open GlobalTheory.AdelicU
variable {D : D7} {v : FinPl D}
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
    (v : HeightOneSpectrum (𝓞 F)) (z : AF F ⊗[F] E) :
    sigR _ σ (compFin F E v z) = compFin F E v (sigR _ σ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a x => simp [sigR, compFin]
  | add y z hy hz => simp only [map_add, hy, hz]
