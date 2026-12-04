-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.actsLin_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:41:59.960981+00:00
-- url     : https://prove2.me/submissions/98afc69c-b65a-4583-a75c-8e16c19a09de

import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Theorems.hex_fe.hex_97.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_actPull_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {S T : HSp D} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    {Tm : (WO S T → ℂ) →ₗ[ℂ] (WO S T → ℂ)} {e : AE D} {Λ : AddSubgroup (WO S T)} {p q : GA D S × GA D T} {c d : ℂ}
    (hp : ActsLin om Tm e Λ p c) (hq : ActsLin om Tm e Λ q d)
    (hsb : ∀ Φ, IsSBHalf e Λ Φ → IsSBHalf e Λ (actPull q Φ)) : ActsLin om Tm e Λ (p * q) (c * d) := by
  intro Φ hΦ
  rw [map_mul, Module.End.mul_apply, hq Φ hΦ, LinearMap.map_smul, hp _ (hsb Φ hΦ), actPull_mul, smul_smul, mul_comm d c]
end Formalism.IndefR.Fin.LevelGroupLemmas
