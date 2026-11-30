-- Prove2me | Theorems.hex_25.hex_47.Thm_Formalism_MainNotions_LemmaBAlt_psi_eq_prod_superset
-- name    : Formalism.MainNotions.LemmaBAlt.psi_eq_prod_superset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:02.519636+00:00
-- url     : https://prove2.me/theorems/25477760-887c-5369-a11a-4c7792247b59
-- title:
--   Lemma BAlt: psi eq prod superset
-- statement:
--   The Lemma BAlt construction uses the psi eq prod superset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/JointTypeLatticeSaturated.lean#L137-L144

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

theorem Formalism.MainNotions.LemmaBAlt.psi_eq_prod_superset (R : Type*) [CommRing R] {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ)
    (I : ℤ → Finset (Fin n)) (hI : ∀ c, c ∉ colRange mu → I c = ∅) (s : Finset ℤ) (hs : colRange mu ⊆ s) :
    Psi R mu I = ∏ c ∈ s, Kcol R mu c N (I c) := by sorry
