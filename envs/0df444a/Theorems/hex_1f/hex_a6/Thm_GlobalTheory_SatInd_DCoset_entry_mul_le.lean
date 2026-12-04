-- Prove2me | Theorems.hex_1f.hex_a6.Thm_GlobalTheory_SatInd_DCoset_entry_mul_le
-- name    : GlobalTheory.SatInd.DCoset.entry_mul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:30:55.125706+00:00
-- url     : https://prove2.me/theorems/1fa61de3-1084-53bc-8d23-2a0704e6a19a
-- title:
--   DCoset: entry mul le
-- statement:
--   The DCoset construction uses the entry mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L125-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryDoubleCosetFiniteLeftCosets.lean#L125-L131

import Definitions.hex_5f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GEquivIntL
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDoubleCosetFiniteLeftCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial Formalism.UG GlobalTheory.SatInd
noncomputable section
open GlobalTheory GlobalTheory.SatInd GlobalTheory.SatInd.DCoset
variable {K : Type} [Field K] [Valued K (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.SatInd.DCoset.entry_mul_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) K} {α β : WithZero (Multiplicative ℤ)}
    (hA : ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (A i j) ≤ α)
    (hB : ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) (B i j) ≤ β) :
    ∀ i j, (Valued.v : Valuation K (WithZero (Multiplicative ℤ))) ((A * B) i j) ≤ α * β := by sorry
