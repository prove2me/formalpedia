-- Prove2me | Theorems.hex_41.hex_68.Thm_GlobalTheory_CompanionTheory_RmCharacter_weylChar_eq_gtChar
-- name    : GlobalTheory.CompanionTheory.RmCharacter.weylChar_eq_gtChar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:53:02.775422+00:00
-- url     : https://prove2.me/theorems/41687d00-2b03-5c08-97fe-e42fe046178a
-- title:
--   Rm Character: weyl Char eq gt Char
-- statement:
--   The Rm Character construction uses the weyl Char eq gt Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylCharEqGtChar.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeylCharEqGtChar.lean#L51-L57

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_cd.hex_d0.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_AntitoneOfMemInterl
import Definitions.hex_c6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualWeylModuleInvRationalPointEqConjCharAt
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeylCharEqGtChar
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RmCharacter
open ReciprocityTheory.ChartRestriction.TR.Weyl PositivityTheory.RgBcC

theorem GlobalTheory.CompanionTheory.RmCharacter.weylChar_eq_gtChar {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) (t : Fin n → ℂ) (h0 : ∀ a, t a ≠ 0)
    (ht : Function.Injective t) : weylChar lam t = gtChar n lam t := by sorry
