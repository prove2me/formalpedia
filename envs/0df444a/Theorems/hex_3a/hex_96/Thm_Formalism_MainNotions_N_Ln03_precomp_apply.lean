-- Prove2me | Theorems.hex_3a.hex_96.Thm_Formalism_MainNotions_N_Ln03_precomp_apply
-- name    : Formalism.MainNotions.N.Ln03.precomp_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:34.435697+00:00
-- url     : https://prove2.me/theorems/3a96e3ec-e304-4e51-a08b-5034baf57e5f
-- title:
--   Ln03: precomp apply
-- statement:
--   The Ln03 construction uses the precomp apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEvalPsPi.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MapEvalPsPi.lean#L78-L79

import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_96.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_LinkRing
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable (LL : Type) [Field LL] (l : ℕ) [Fact l.Prime]

theorem Formalism.MainNotions.N.Ln03.precomp_apply (s : ℕ) (a : (ZMod (l ^ (s + 1)))ˣ) (f : LevelStatements.Link.Ks LL l s) (ζ : Rs LL l s) :
    precomp LL l s a f ζ = f (powR LL l s a ζ) := by sorry
