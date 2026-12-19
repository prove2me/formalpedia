-- Prove2me | solution 1 for JwsAlgKey.alg_confusion_example
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:45:54.641083+00:00
-- url     : https://prove2.me/submissions/19975516-c263-4be6-b0e3-87b12c076c3e

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

theorem aux_main_alg_confusion_example :
    KeysWF (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) (fun _ _ => True) "RS256" 1 ∧
    ¬ accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) (fun _ _ => True) "HS256" 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk k' hk' _
    simp at hk hk'
    subst hk; subst hk'; rfl
  · refine ⟨by simp, ⟨1, "RS256"⟩, by simp, rfl, rfl, trivial⟩
  · rintro ⟨_, k, hk, _, halg, _⟩
    simp at hk
    subst hk
    simp at halg

end JwsAlgKey

open JwsAlgKey

theorem solution :
    KeysWF (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) ∧
    accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) (fun _ _ => True) "RS256" 1 ∧
    ¬ accepts (⟨["RS256", "HS256"], [⟨1, "RS256"⟩]⟩ : Config String ℕ) (fun _ _ => True) "HS256" 1 :=
  JwsAlgKey.aux_main_alg_confusion_example
