-- Prove2me | solution 1 for GlobalTheory.UnRep.StdInhab.moved_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:54:49.180413+00:00
-- url     : https://prove2.me/submissions/3a49e515-d84b-4722-a3cd-5de093ef3fab

import Mathlib
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermForm
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_25.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StandardHermitianFormHostFieldInhabitant
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_UnRep_StdInhab_bar_bar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnRep GlobalTheory.UnRep.StdInhab
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.UnRep.StdInhab
theorem _root_.solution (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (P : Ideal (𝓞 E)) :
    Moved (IsCMField.complexConj E) P ↔ P.map (H.bar : 𝓞 E →+* 𝓞 E) ≠ P := by
  constructor
  · rintro ⟨a, ha, b, hb, hbP⟩ e
    apply hbP
    have : b = H.bar a := by
      apply Subtype.ext
      show (b : E) = ((H.bar a : 𝓞 E) : E)
      rw [hb, H.bar_eq]
    rw [this, ← e]
    exact Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) ha
  · intro hne
    by_contra hm
    have key : ∀ a ∈ P, H.bar a ∈ P := by
      intro a ha
      by_contra hb
      exact hm ⟨a, ha, H.bar a, H.bar_eq a, hb⟩
    apply hne
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact key a ha
    · intro a ha
      rw [← bar_bar H a]
      exact Ideal.mem_map_of_mem (H.bar : 𝓞 E →+* 𝓞 E) (key a ha)
end GlobalTheory.UnRep.StdInhab
