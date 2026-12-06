-- Prove2me | Theorems.hex_22.hex_94.Thm_GlobalTheory_PlaneSkewIdeal_count_eq_zero
-- name    : GlobalTheory.PlaneSkewIdeal.count_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:26:25.93571+00:00
-- url     : https://prove2.me/theorems/2294a6b9-1bd4-5ce1-8229-ff1a296146c9
-- title:
--   Plane Skew Ideal: count eq zero
-- statement:
--   The Plane Skew Ideal construction uses the count eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L54-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneSkewIdealCoprimeLt.lean#L54-L79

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

theorem GlobalTheory.PlaneSkewIdeal.count_eq_zero {I : FractionalIdeal (𝓞 E)⁰ E} (h : ∀ s ∈ I, w.valuation E s ≤ 1) {u : E} (hu : u ∈ I)
    (hu1 : w.valuation E u = 1) : FractionalIdeal.count E w I = 0 := by sorry
