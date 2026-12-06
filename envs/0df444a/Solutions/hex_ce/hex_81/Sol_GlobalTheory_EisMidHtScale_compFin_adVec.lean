-- Prove2me | solution 1 for GlobalTheory.EisMidHtScale.compFin_adVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:07.668704+00:00
-- url     : https://prove2.me/submissions/c7a92f71-bc91-4bcc-9cf2-e286a47d7408

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_80.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyLocalLatticeCompletionEqCoordinateLatt
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ff.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariant
import Theorems.hex_03.hex_3d.Thm_GlobalTheory_Doubling_absE_apply
import Theorems.hex_ca.hex_41.Thm_GlobalTheory_Doubling_absE_inclR
import Theorems.hex_f7.hex_3d.Thm_GlobalTheory_Doubling_absEv_apply
import Theorems.hex_ab.hex_20.Thm_GlobalTheory_Doubling_absEw_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.EisMidHtScale
open GlobalTheory.Doubling (absEv absEw absE_apply absEv_apply absEw_apply unitFin unitInf finite_mulSupport_absEv absE_inclR)
open GlobalTheory.EisMidHt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.EisMidHtScale
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (z : Fin n → E) (i : Fin n) :
    compFin F E v (adVec F z i) = (1 : Fv F v) ⊗ₜ[F] z i :=
  show compFin F E v ((1 : AF F) ⊗ₜ[F] z i) = _ from congrArg (· ⊗ₜ[F] z i) (map_one (evFin F v))
end GlobalTheory.EisMidHtScale
