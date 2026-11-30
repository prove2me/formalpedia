-- Prove2me | solution 1 for GlobalTheory.T.isHostDatum_kap_lam0_of_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:41:09.492136+00:00
-- url     : https://prove2.me/submissions/f499a6a8-309a-4195-bc1b-f32215215281

import Mathlib
import Definitions.hex_4e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatum
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_60.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatumStatement
import Theorems.hex_a3.hex_0a.Thm_GlobalTheory_LamTie_toricCharacter_isCMHostValueDatum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Z : LamDat D), Z.Ok → ∀ (l : ℕ) (j a : Fin D.R.m) (s : ℕ), 1 ≤ s → (s : ℤ) ≤ (BlochKatoReduction.Gen.NFun D.R : ℤ) + 1 → IsHostDatum D.host (phi D.host) s (Z.kap j a s) (cond0 D.host Z.w0) (Z.lam0 l j a) := by
  first | exact @GlobalTheory.LamTie.toricCharacter_isCMHostValueDatum | exact GlobalTheory.LamTie.toricCharacter_isCMHostValueDatum | (intros; apply GlobalTheory.LamTie.toricCharacter_isCMHostValueDatum <;> assumption)
end _root_.GlobalTheory.T
