-- Prove2me | solution 1 for Formalism.L2.gens_hypsTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:55:59.710715+00:00
-- url     : https://prove2.me/submissions/68f0efb2-9aba-4601-8906-a3fae4f55220

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (B : NLocBase D M) (hstd : HeckeStdTw B) {j : ℕ} {w : D.what₂.places.Pl} (h1 : 1 ≤ j)
    (h2 : j ≤ D.R.m) (hw : LocPl D j w) :
    (∀ a ∈ heckeGens B j w, ∀ b ∈ heckeGens B j w, Commute a b) ∧
      (∀ a ∈ heckeGens B j w, ⨆ μ, a.maxGenEigenspace μ = ⊤) ∧
      (∀ a ∈ heckeGens B j w, ∀ μ, a.maxGenEigenspace μ ≠ ⊥ →
        μ ∈ (algebraMap (B.Oc j w) (FractionRing (B.Oc j w))).range) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, k, hvk, rfl⟩ _ ⟨v', k', hvk', rfl⟩
    exact (hstd j w h1 h2 hw).1 v k v' k' hvk hvk'
  · rintro _ ⟨v, k, hvk, rfl⟩
    exact B.split j w v k hvk
  · rintro _ ⟨v, k, hvk, rfl⟩
    exact (hstd j w h1 h2 hw).2 v k hvk
end Formalism.L2
