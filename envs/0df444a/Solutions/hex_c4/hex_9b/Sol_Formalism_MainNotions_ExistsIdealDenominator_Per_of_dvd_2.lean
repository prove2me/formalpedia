-- Prove2me | solution 2 for Formalism.MainNotions.ExistsIdealDenominator.Per.of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:10.707184+00:00
-- url     : https://prove2.me/submissions/d2a646ab-ef3c-4cc5-b269-09e8ff72de82

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.ExistsIdealDenominator
namespace Per
theorem _root_.solution {L V : Type} [AddCommGroup L] {a N : ℕ} {φ : L → V} (h : Per a φ) (hd : a ∣ N) :
    Per N φ := by
  obtain ⟨c, rfl⟩ := hd
  intro x z
  have e : ((a * c : ℕ) : ℤ) • z = (a : ℤ) • ((c : ℤ) • z) := by rw [smul_smul]; push_cast; rfl
  rw [e]; exact h x _
end Per
end Formalism.MainNotions.ExistsIdealDenominator
