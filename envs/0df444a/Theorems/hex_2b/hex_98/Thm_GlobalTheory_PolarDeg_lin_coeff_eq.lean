-- Prove2me | Theorems.hex_2b.hex_98.Thm_GlobalTheory_PolarDeg_lin_coeff_eq
-- name    : GlobalTheory.PolarDeg.lin_coeff_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:42:45.514653+00:00
-- url     : https://prove2.me/theorems/2b985ab6-b076-5537-9c1c-cfbcf29a8968
-- title:
--   Polar Deg: lin coeff eq
-- statement:
--   The Polar Deg construction uses the lin coeff eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreeMixedLinearRoot.lean#L11-L23

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.PolarDeg

theorem GlobalTheory.PolarDeg.lin_coeff_eq {ι κ : Type} (s : Finset ι) (s' : Finset κ) (a : ι → ℝ) (e : ι → ℕ) (b : κ → ℝ) (e' : κ → ℕ)
    (h : ∀ t : ℝ, ∑ i ∈ s, a i * t ^ e i = ∑ j ∈ s', b j * t ^ e' j) :
    ∑ i ∈ s, (if e i = 1 then a i else 0) = ∑ j ∈ s', (if e' j = 1 then b j else 0) := by sorry
