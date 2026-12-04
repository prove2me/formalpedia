-- Prove2me | solution 1 for GlobalTheory.T.idealVal_different_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:21:26.662899+00:00
-- url     : https://prove2.me/submissions/2cabbbe7-e80e-457c-83ed-2e5665af153b

import Mathlib
import Definitions.hex_e4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphism
import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_d4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineOneParameterHomomorphismStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_3b.hex_5c.Thm_GlobalTheory_UnrEuler_idealVal_diffE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], Algebra.Unramified (𝓞 F) (𝓞 E) → ∀ ν : Chr F E, (∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1) → (∀ w : HeightOneSpectrum (𝓞 E), FractionalIdeal.count E w (diffE E) ≠ 0 → UnrAt ν w) → idealVal ν (diffE E) = 1 := by
  first | exact @GlobalTheory.UnrEuler.idealVal_diffE | exact GlobalTheory.UnrEuler.idealVal_diffE | (intros; apply GlobalTheory.UnrEuler.idealVal_diffE <;> assumption)
end _root_.GlobalTheory.T
