-- Prove2me | Theorems.hex_1a.hex_82.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lemGAx_F_mono
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.S9.lemGAx_F_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:22.656335+00:00
-- url     : https://prove2.me/theorems/1a82e760-2a8f-548b-8634-ccb667172cb9
-- title:
--   S9: lem GAx F mono
-- statement:
--   The S9 construction uses the lem GAx F mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QPowSmulFrobeniusMem.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/QPowSmulFrobeniusMem.lean#L24-L27

import Definitions.hex_83.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaGsOfLemGAB
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_61.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_IsExpSmulA
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_00.hex_5f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QPowSmulFrobeniusMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.MainNotions.N.Pv.LocalLengthBound.Ser
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.RamifiedCoefficientChains.S9.lemGAx_F_mono (B K : ℤ) (c : M) : Monotone (lemGAx_F (R := R) B K c) := by sorry
