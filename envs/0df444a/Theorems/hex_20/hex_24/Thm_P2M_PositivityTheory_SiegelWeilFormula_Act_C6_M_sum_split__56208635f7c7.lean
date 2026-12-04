-- Prove2me | Theorems.hex_20.hex_24.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C6_M_sum_split__56208635f7c7
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C6_M_sum_split__56208635f7c7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:08:43.864547+00:00
-- url     : https://prove2.me/theorems/20247902-014e-5bda-bd99-8150e5d0ee3a
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C6 M sum split  56208635f7c7: P2 M Positivity Theory Siegel Weil Formula Act C6 M sum split  56208635f7c7
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C6 M sum split  56208635f7c7 construction uses the P2 M Positivity Theory Siegel Weil Formula Act C6 M sum split  56208635f7c7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean#L47-L55

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6 PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
variable {s e i₀}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C6_M_sum_split__56208635f7c7 {A : Type} [AddCommMonoid A] {m : ℕ} (em : Fin m → Fin n) (hem : Function.Injective em)
    (hrng : ∀ k, k ≠ i₀ ↔ k ∈ Set.range em) (f : Fin n → A) : ∑ a, f a = f i₀ + ∑ j, f (em j) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C6».«M».«sum_split'» := P2M_PositivityTheory_SiegelWeilFormula_Act_C6_M_sum_split__56208635f7c7
