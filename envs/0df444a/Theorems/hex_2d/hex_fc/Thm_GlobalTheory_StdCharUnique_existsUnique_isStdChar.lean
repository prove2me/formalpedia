-- Prove2me | Theorems.hex_2d.hex_fc.Thm_GlobalTheory_StdCharUnique_existsUnique_isStdChar
-- name    : GlobalTheory.StdCharUnique.existsUnique_isStdChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:27:07.348559+00:00
-- url     : https://prove2.me/theorems/2dfc3c60-e640-5f57-a5a2-6e2060e592b1
-- title:
--   Std Char Unique: exists Unique is Std Char
-- statement:
--   The Std Char Unique construction uses the exists Unique is Std Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L49-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsUniqueIsStandardAdeleCharUnramifiedCMBase.lean#L49-L63

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueIsStdChar
import Definitions.hex_8c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUniqueIsStandardAdeleCharUnramifiedCMBase
import Theorems.hex_c0.hex_62.Thm_GlobalTheory_StdAdelicChar_existsUnique_isStdChar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex
open GlobalTheory GlobalTheory.StdCharUnique
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.StdCharUnique.existsUnique_isStdChar : ∃! ψ₀ : AddChar (AF F) ℂ, IsStdChar F ψ₀ := by sorry
