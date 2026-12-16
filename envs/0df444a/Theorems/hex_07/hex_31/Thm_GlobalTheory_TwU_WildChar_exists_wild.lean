-- Prove2me | Theorems.hex_07.hex_31.Thm_GlobalTheory_TwU_WildChar_exists_wild
-- name    : GlobalTheory.TwU.WildChar.exists_wild
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:15.449483+00:00
-- url     : https://prove2.me/theorems/07319920-964b-5d90-b974-4057424c7f69
-- title:
--   Wild Char: exists wild
-- statement:
--   The Wild Char construction uses the exists wild property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L84-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TwistEmptyOfChartsEx.lean#L84-L161

import Mathlib
import Definitions.hex_0f.hex_40.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ReadsMove
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_0b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TwistEmptyOfChartsEx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.WildChar
open _root_.Formalism.L2.Col _root_.Formalism.L2.DIV _root_.Formalism.L2.Ker _root_.Formalism.UG _root_.Formalism.L2.Forms
open NumberField IsDedekindDomain _root_.Formalism.BasicNotions _root_.Formalism.MainNotions GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)

theorem GlobalTheory.TwU.WildChar.exists_wild (P : HeightOneSpectrum (𝓞 E)) (hP : conjPrime₂ P ≠ P)
    (hu : ∀ w : HeightOneSpectrum (𝓞 E), conjPrime₂ w = P → w.under (𝓞 F) = P.under (𝓞 F)) (N : ℕ) (hN : 0 < N) (M : ℕ) (hM : M ≠ 0) :
    ∃ (s : (AfE F E)ˣ) (η : (P.adicCompletion E)ˣ →* ℂˣ), sigR hc.sig _ (s : AfE F E) * s = 1 ∧
      (∀ v, v ≠ P.under (𝓞 F) → prV (E := E) v (s : AfE F E) = 1) ∧ (∃ r ∈ RInt F E, (s : AfE F E) - 1 = M * r) ∧
      (∀ y : (P.adicCompletion E)ˣ, (∃ e : E, (y : P.adicCompletion E) = algebraMap E _ e) → η y = 1) ∧
      η (Units.map (adAt F P).toMonoidHom (s ^ N)) ≠ 1 := by sorry
