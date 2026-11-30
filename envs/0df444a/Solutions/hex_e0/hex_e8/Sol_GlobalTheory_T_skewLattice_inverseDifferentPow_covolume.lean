-- Prove2me | solution 1 for GlobalTheory.T.skewLattice_inverseDifferentPow_covolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:15:04.460135+00:00
-- url     : https://prove2.me/submissions/83f6d635-ec57-495b-9afe-7a4e881d0513

import Mathlib
import Definitions.hex_72.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SkewLatticeInverseDifferentPowCovolume
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SkewLatticeInverseDifferentPowCovolumeStatement
import Theorems.hex_57.hex_44.Thm_GlobalTheory_SnMass_SkewVol_skew_covol_dInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → Algebra.FormallyUnramified (𝓞 F) (𝓞 E) → ∀ (t : ℕ) (c : ℝ), 0 < c → HasDom volume (skewLat (σ : E →+* E) (dInv E (2 * t)) c : Set (InfinitePlace E → ℝ)) (ENNReal.ofReal (|(NumberField.discr F : ℝ)| ^ (1 / 2 - 2 * (t : ℝ)) * c ^ Fintype.card (InfinitePlace E))) := by
  first | exact @GlobalTheory.SnMass.SkewVol.skew_covol_dInv | exact GlobalTheory.SnMass.SkewVol.skew_covol_dInv | (intros; apply GlobalTheory.SnMass.SkewVol.skew_covol_dInv <;> assumption)
end _root_.GlobalTheory.T
