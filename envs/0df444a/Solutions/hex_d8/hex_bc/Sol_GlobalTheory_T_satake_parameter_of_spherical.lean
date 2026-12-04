-- Prove2me | solution 1 for GlobalTheory.T.satake_parameter_of_spherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:51:26.67977+00:00
-- url     : https://prove2.me/submissions/5eccc5d3-2649-47b9-bc22-18d677750b77

import Mathlib
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSpherical
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_8a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSphericalStatement
import Theorems.hex_99.hex_b6.Thm_GlobalTheory_LFun_ExSatGL_exists_hasSatGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V), GlobalTheory.LGrp.IsSpherical ρ (KGL w n) → (∀ h ∈ Hecke ℂ (KGL w n), ∃ c : ℂ, ∀ x ∈ fixed ρ (KGL w n), heckeVec ρ (KGL w n) h x = c • x) → ∃ B, HasSatGL w ρ B := by
  first | exact @GlobalTheory.LFun.ExSatGL.exists_hasSatGL | exact GlobalTheory.LFun.ExSatGL.exists_hasSatGL | (intros; apply GlobalTheory.LFun.ExSatGL.exists_hasSatGL <;> assumption)
end _root_.GlobalTheory.T
