-- Prove2me | Theorems.hex_05.hex_ef.Thm_Formalism_MainNotions_N_Ln03_K8_combine_prod
-- name    : Formalism.MainNotions.N.Ln03.K8.combine_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:56:11.596121+00:00
-- url     : https://prove2.me/theorems/05ef51e5-0af8-51e6-83d9-32fad6ad511a
-- title:
--   K8: combine prod
-- statement:
--   The K8 construction uses the combine prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CombineProd.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/CombineProd.lean#L37-L52

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_39.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCoprimeDvdSub
import Definitions.hex_50.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_CombineProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem Formalism.MainNotions.N.Ln03.K8.combine_prod (l q : R) (a : ℕ → R) (m : ℕ)
    (h : ∀ s < m, ∃ j : ℕ, l ^ j ∈ Ideal.span ({a s, q} : Set R)) :
    ∃ j : ℕ, l ^ j ∈ Ideal.span ({∏ s ∈ Finset.range m, a s, q} : Set R) := by sorry
