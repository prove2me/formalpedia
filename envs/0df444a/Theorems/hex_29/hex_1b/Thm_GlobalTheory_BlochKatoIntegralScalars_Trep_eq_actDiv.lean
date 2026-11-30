-- Prove2me | Theorems.hex_29.hex_1b.Thm_GlobalTheory_BlochKatoIntegralScalars_Trep_eq_actDiv
-- name    : GlobalTheory.BlochKatoIntegralScalars.Trep_eq_actDiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:21:07.177633+00:00
-- url     : https://prove2.me/theorems/291b9c05-133c-5ef5-bbcc-38511ba07407
-- title:
--   Bloch Kato Integral Scalars: Trep eq act Div
-- statement:
--   The Bloch Kato Integral Scalars construction uses the Trep eq act Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean#L116-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralOfNormLeOne.lean#L116-L129

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BlochKatoIntegralScalars

theorem GlobalTheory.BlochKatoIntegralScalars.Trep_eq_actDiv (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ) (ψ : GE D →* (D.ntw.Ok i k)ˣ)
    (g : GE D) (hg : ψ g = 1) (x : Fin D.R.r → KmodO (D.ntw.Ok i k)) :
    Gen.Trep i s k ψ g x = actDiv (Formalism.MainNotions.N.mapRep (toOk D i k) (latT D i s)) g x := by sorry
