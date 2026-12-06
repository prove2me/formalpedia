-- Prove2me | solution 2 for GlobalTheory.T.count_conj_ideal_eq_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:43:45.475997+00:00
-- url     : https://prove2.me/submissions/71ad7b7d-c946-4d82-8542-a4d5c39ab567

import Mathlib
import Definitions.hex_40.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLine
import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_58.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapUniformizationLineStatement
import Theorems.hex_3d.hex_15.Thm_GlobalTheory_ConjCount_count_conjI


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
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (𝔠 : FractionalIdeal (𝓞 E)⁰ E), 𝔠 ≠ 0 → ∀ w : HeightOneSpectrum (𝓞 E), ∃ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 F) = w.under (𝓞 F) ∧ FractionalIdeal.count E w (conjI σ 𝔠) = FractionalIdeal.count E w' 𝔠 := by
  first | exact @GlobalTheory.ConjCount.count_conjI | exact GlobalTheory.ConjCount.count_conjI | (intros; apply GlobalTheory.ConjCount.count_conjI <;> assumption)
end _root_.GlobalTheory.T
