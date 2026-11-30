-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.xxz_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:45:06.065449+00:00
-- url     : https://prove2.me/submissions/999e8510-120f-47e0-a853-7dc1057c3476

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Theorems.hex_1a.hex_03.Thm_Formalism_MainNotions_LemmaBAlt_pairPath_of_path

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (O : Type) [CommRing O] {N r K : ℕ} [NeZero r] [NeZero K] (LL : Letters (Fin N))
    (B : Fin N → ℕ) (hK : N + r ≤ K) (PP : Set ((Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ)))
    (hPP : ∀ q ∈ PP, ∃ P : PPath (r + K) N LL B, P.mu = joinPT q.1 q.2) :
    XXZ O PP = Submodule.span O (pvec O r K LL B '' {x | (x.1.1.1, x.1.2.1) ∈ PP}) := by
  unfold XXZ
  congr 1
  ext G
  constructor
  · rintro ⟨q, hq, I', I'', h1, h2, rfl⟩
    exact ⟨⟨((q.1, I'), (q.2, I'')), pairPath_of_path D LL B hK _ _ (hPP q hq), h1, h2⟩, hq, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, x.1.1.2, x.1.2.2, x.2.2.1, x.2.2.2, rfl⟩
end Formalism.MainNotions.LemmaBAlt
