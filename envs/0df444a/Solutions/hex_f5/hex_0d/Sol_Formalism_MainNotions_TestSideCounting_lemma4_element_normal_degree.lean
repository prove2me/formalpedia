-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.lemma4_element_normal_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:06:59.076224+00:00
-- url     : https://prove2.me/submissions/f7125524-70cc-4066-a60c-8c9b28624a32

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Definitions.hex_79.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Lemma4ElementZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {p n' r : ℕ} [NeZero n'] {K : ℕ} [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    {Fr : Frames n' r} {N₁ G' cP : ℕ} {deg : Fin n' → ℕ} {Y : ℝ} {k : ℕ} (hk : k = r + K) {o : ℕ}
    {sig : MvPolynomial (TV n' k) (KK O)} (hs : OneSidedLemma4Element p K O Fr N₁ G' cP deg Y hk o sig) :
    ∀ mm ∈ sig.support, normDeg r mm = o := by
  subst hk
  obtain ⟨n, obd, xi, dd, mon, -, -, -, -, h5, rfl⟩ := hs
  have hren : rename (castVK (n' := n') (rfl : r + K = r + K)) (monPh O K p Fr mon xi) = monPh O K p Fr mon xi := by
    have : (castVK (n' := n') (rfl : r + K = r + K)) = id := by
      funext v
      rfl
    rw [this, rename_id_apply]
  rw [hren]
  intro mm hmm
  exact h5 mm (support_map_subset _ _ hmm)
end Formalism.MainNotions.TestSideCounting
