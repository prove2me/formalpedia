-- Prove2me | solution 1 for Formalism.MainNotions.N.LocalShareBounds.bad_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:31:32.224931+00:00
-- url     : https://prove2.me/submissions/6d65ead8-47ab-4eef-a385-476ba57cfe60

import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.LocalShareBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial Filter Topology
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.N.LocalShareBounds
theorem _root_.solution (k : Fin 2) (t : Tup D k) (hlab : ∀ v, IsLab D k (t v)) (hbad : ¬ goodAt D k t) :
    (∃ v, ¬ Squarefree (t v)) ∨ (∃ v, Eii D k (t v)) ∨
      (∃ v j, Eiii D k (D.nd.chiT k v j) (t v) ∨ Eiii D k (D.nd.chiT k v j)⁻¹ (t v)) ∨
      (∃ a ∈ Finset.Icc 1 (D.R.r / 2), ∀ v, Eiv D k a (t v)) ∨ (∀ v, Ev D k (t v)) := by
  by_contra hno
  push Not at hno
  obtain ⟨hsq, hii, hiii, hiv, hv⟩ := hno
  apply hbad
  unfold goodAt
  have : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  have key : ∀ χ : D.nd.PlG k → Fin D.R.m → (ZMod (D.host.g k))ˣ, (∀ v j, ¬ Eiii D k (χ v j) (t v)) →
      Formalism.CyclotomicNorms.IsGood D.R.r (D.host.g k) t χ := by
    intro χ hχ
    refine ⟨hlab, hsq, ?_, ?_, ?_, ?_⟩
    · intro ℓ hℓ hbb v
      have h := hii v
      unfold Eii at h
      push Not at h
      exact h (hlab v) (hsq v) ℓ hℓ hbb
    · intro ℓ hℓ hne v j
      have h := hχ v j
      unfold Eiii at h
      push Not at h
      exact h (hlab v) (hsq v) ℓ hℓ hne
    · intro a ha1 ha2
      obtain ⟨v, hv'⟩ := hiv a (Finset.mem_Icc.2 ⟨ha1, by omega⟩)
      exact ⟨v, fun hq => hv' ⟨hlab v, hsq v, hq⟩⟩
    · obtain ⟨v, hv'⟩ := hv
      by_contra hn
      apply hv'
      refine ⟨hlab v, hsq v, ?_⟩
      rintro ⟨q, hq⟩
      exact hn ⟨v, q, hq⟩
  exact ⟨key _ fun v j => (hiii v j).1, key _ fun v j => (hiii v j).2⟩
end Formalism.MainNotions.N.LocalShareBounds
