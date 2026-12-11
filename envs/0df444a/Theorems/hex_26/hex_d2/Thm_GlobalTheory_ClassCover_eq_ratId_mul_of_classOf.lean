-- Prove2me | Theorems.hex_26.hex_d2.Thm_GlobalTheory_ClassCover_eq_ratId_mul_of_classOf
-- name    : GlobalTheory.ClassCover.eq_ratId_mul_of_classOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T16:48:03.088249+00:00
-- url     : https://prove2.me/theorems/26d24b7e-d578-5969-a3bb-f52fdc9f54d2
-- title:
--   Class Cover: eq rat Id mul of class Of
-- statement:
--   The Class Cover construction uses the eq rat Id mul of class Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecomposition.lean#L29-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesFiniteClassDecomposition.lean#L29-L63

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowNormOneIdeleEqPrincipalMulIntegralUnit
import Definitions.hex_ca.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesFiniteClassDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
noncomputable section
open GlobalTheory GlobalTheory.ClassCover
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.ClassCover.eq_ratId_mul_of_classOf (ι : AfE ℚ L ≃+* FiniteAdeleRing (𝓞 L) L) (hι : GlobalTheory.TwU.IsAdIso ι) (x : (AfE ℚ L)ˣ)
    (hc : ReciprocityTheory.Neutral.Bridge.HCFR.classOf L (toIdeles (Units.map ι.toRingHom.toMonoidHom x)) = 1) :
    ∃ (a : Lˣ) (k : (AfE ℚ L)ˣ), k ∈ intU ℚ L ∧ x = ratId ℚ L a * k := by sorry
