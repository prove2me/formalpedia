-- Prove2me | Theorems.hex_46.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_multiset_prod
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_multiset_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:32:31.702344+00:00
-- url     : https://prove2.me/theorems/46864c2b-5345-42b5-a2d9-c7d1a304e06e
-- title:
--   Pf: v Ge K multiset prod
-- statement:
--   The Pf construction uses the v Ge K multiset prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L110-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/TheoremOfAlternateForm.lean#L110-L120

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_multiset_prod (hfr : IsFractionRing X.G.O X.G.Kf) {ι : Type*} (f : ι → X.G.Kf) (μ : ℝ)
    (s : Multiset ι) (h : ∀ i ∈ s, X.vGeK (f i) μ) : X.vGeK (s.map f).prod ((Multiset.card s : ℝ) * μ) := by sorry
