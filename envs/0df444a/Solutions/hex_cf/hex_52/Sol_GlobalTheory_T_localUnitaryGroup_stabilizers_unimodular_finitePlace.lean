-- Prove2me | solution 1 for GlobalTheory.T.localUnitaryGroup_stabilizers_unimodular_finitePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:57:13.882126+00:00
-- url     : https://prove2.me/submissions/a2979164-16d2-44ab-a9b6-92ecf40bbbe0

import Mathlib
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlacStatement
import Theorems.hex_91.hex_c0.Thm_GlobalTheory_LocalUnitaryUnimod_unimodularOver_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ v : HeightOneSpectrum (𝓞 F), UnimodularOver (Fv F v) σ J := by
  first | exact @GlobalTheory.LocalUnitaryUnimod.unimodularOver_adicCompletion | exact GlobalTheory.LocalUnitaryUnimod.unimodularOver_adicCompletion | (intros; apply GlobalTheory.LocalUnitaryUnimod.unimodularOver_adicCompletion <;> assumption)
end _root_.GlobalTheory.T
