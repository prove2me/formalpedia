-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.range_pvec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:11:51.271218+00:00
-- url     : https://prove2.me/submissions/102fcd06-a82a-4fa9-bc6d-08c00f00eda2

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated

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
theorem _root_.solution (O : Type) [CommRing O] {N r K : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    Set.range (pvec O r K LL B) = {G | ∃ (nu : Fin (N + 1) → Fin r → ℤ) (ka : Fin (N + 1) → Fin K → ℤ)
      (I' : ℤ → Finset (Fin r)) (I'' : ℤ → Finset (Fin K)), PairPath LL B nu ka ∧ IsSt nu I' ∧ IsSt ka I'' ∧
      G = PsiPl O nu I' * PsiTan O ka I''} := by
  ext G
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, _, _, _, x.2.1, x.2.2.1, x.2.2.2, rfl⟩
  · rintro ⟨nu, ka, I', I'', h1, h2, h3, rfl⟩
    exact ⟨⟨((nu, I'), (ka, I'')), h1, h2, h3⟩, rfl⟩
end Formalism.MainNotions.LemmaBAlt
