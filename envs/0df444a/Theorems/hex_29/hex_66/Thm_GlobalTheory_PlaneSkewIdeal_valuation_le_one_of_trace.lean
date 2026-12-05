-- Prove2me | Theorems.hex_29.hex_66.Thm_GlobalTheory_PlaneSkewIdeal_valuation_le_one_of_trace
-- name    : GlobalTheory.PlaneSkewIdeal.valuation_le_one_of_trace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:25:43.860173+00:00
-- url     : https://prove2.me/theorems/296685cc-0143-5921-9787-098222f67399
-- title:
--   Plane Skew Ideal: valuation le one of trace
-- statement:
--   The Plane Skew Ideal construction uses the valuation le one of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L81-L102

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_25.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentCoprimeAtGoodPlacesStatement
import Definitions.hex_a1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open scoped nonZeroDivisors Matrix TensorProduct
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewIdeal
variable {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.PlaneSkewIdeal.valuation_le_one_of_trace (hw : FractionalIdeal.count E w (diffE E) = 0) {x : E}
    (hx : ∀ o : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (o * x))) : w.valuation E x ≤ 1 := by sorry
