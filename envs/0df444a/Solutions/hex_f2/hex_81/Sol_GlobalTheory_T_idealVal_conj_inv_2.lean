-- Prove2me | solution 2 for GlobalTheory.T.idealVal_conj_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:13:10.680384+00:00
-- url     : https://prove2.me/submissions/94067621-3412-4c40-a7bd-b37e00ae747f

import Mathlib
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompatStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_2f.Thm_GlobalTheory_UnrEuler_ConjVal_idealVal_conjI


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
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ ν : Chr F E, (∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1) → ∀ 𝔠 : FractionalIdeal (𝓞 E)⁰ E, 𝔠 ≠ 0 → (∀ w : HeightOneSpectrum (𝓞 E), FractionalIdeal.count E w 𝔠 ≠ 0 → UnrAt ν w) → idealVal ν (conjI σ 𝔠) = (idealVal ν 𝔠)⁻¹ := by
  first | exact @GlobalTheory.UnrEuler.ConjVal.idealVal_conjI | exact GlobalTheory.UnrEuler.ConjVal.idealVal_conjI | (intros; apply GlobalTheory.UnrEuler.ConjVal.idealVal_conjI <;> assumption)
end _root_.GlobalTheory.T
