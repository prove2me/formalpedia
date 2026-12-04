-- Prove2me | Theorems.hex_25.hex_51.Thm_UpperTheory_Gal_NearKilling_word_cons
-- name    : UpperTheory.Gal.NearKilling.word_cons
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:06:32.71147+00:00
-- url     : https://prove2.me/theorems/255184c4-9398-54fe-8339-d38f5cceb900
-- title:
--   Near Killing: word cons
-- statement:
--   The Near Killing construction uses the word cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/LimitEig.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CharpolyFromTrace/LimitEig.lean#L29-L30

import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_LimitEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong
open UpperTheory UpperTheory.Gal UpperTheory.Gal.NearKilling
variable {k Γ I : Type} [Field k] [Group Γ] {a c : ℕ}

theorem UpperTheory.Gal.NearKilling.word_cons (ρ : Γ →* GL (Fin a) k) (p : Γ × k) (L : List (Γ × k)) :
    word ρ (p :: L) = (mat ρ p.1 - p.2 • 1) * word ρ L := by sorry
