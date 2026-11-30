-- Prove2me | Theorems.hex_35.hex_b1.Thm_Formalism_MainNotions_SumRepresentations_brauerNesbitt_matrix
-- name    : Formalism.MainNotions.SumRepresentations.brauerNesbitt_matrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:12:05.299239+00:00
-- url     : https://prove2.me/theorems/35b10b23-d00a-5145-a86f-9782fc1dd054
-- title:
--   Sum Representations: brauer Nesbitt matrix
-- statement:
--   The Sum Representations construction uses the brauer Nesbitt matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L29-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L29-L55

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {Γ : Type} [Group Γ] {k : Type} [Field k] {a : ℕ}

theorem Formalism.MainNotions.SumRepresentations.brauerNesbitt_matrix (ρ ρ' : Γ →* GL (Fin a) k) (h : IsSSRep ρ) (h' : IsSSRep ρ')
    (hc : ∀ g, ((ρ g : GL _ _) : Matrix (Fin a) (Fin a) k).charpoly =
      ((ρ' g : GL _ _) : Matrix (Fin a) (Fin a) k).charpoly) :
    ∃ Pm : GL (Fin a) k, ∀ g, ρ' g = Pm⁻¹ * ρ g * Pm := by sorry
