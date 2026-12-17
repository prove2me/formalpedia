-- Prove2me | Theorems.hex_40.hex_1c.Thm_GlobalTheory_HtNefAbel_sum_mul_le
-- name    : GlobalTheory.HtNefAbel.sum_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:10.943128+00:00
-- url     : https://prove2.me/theorems/401ca9ea-44b0-549f-b6c0-c062856ac6b6
-- title:
--   Ht Nef Abel: sum mul le
-- statement:
--   The Ht Nef Abel construction uses the sum mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefCombinationOfPartialIndicators.lean#L14-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefCombinationOfPartialIndicators.lean#L14-L33

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurves
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefCombinationOfPartialIndicators
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
open GlobalTheory GlobalTheory.HtNefAbel

theorem GlobalTheory.HtNefAbel.sum_mul_le (N : ℕ) : ∀ (g n : Fin N → ℤ) (c : ℤ),
    (∀ i : ℕ, i ≤ N → ∑ a : Fin N, (if a.val < i then g a else 0) ≤ 0) → Antitone n → (∀ a, c ≤ n a) →
    ∑ a, n a * g a ≤ c * ∑ a, g a := by sorry
