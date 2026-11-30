-- Prove2me | Theorems.hex_3a.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DifferentialActionLinearity_CW_dsigW_add
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW.dsigW_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:29:20.516681+00:00
-- url     : https://prove2.me/theorems/3ad90420-798d-5c99-a5b6-6b8207f497ce
-- title:
--   CW: dsig W add
-- statement:
--   The CW construction uses the dsig W add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/DifferentialAction/DifferentialActionLemma/DsigWSmul.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/DifferentialAction/DifferentialActionLemma/DsigWSmul.lean#L13-L28

import Mathlib
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_0e.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_DifferentialAction_DifferentialActionLemma_DsigWSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.DifferentialActionLinearity.CW.dsigW_add (hU : IsURepOn (UH (Hpk k r)) σ) {a b : H} (ha : a ∈ smoothVecs (k := k) (r := r) σ)
    (hb : b ∈ smoothVecs (k := k) (r := r) σ) (W : List (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ))
    (hW : ∀ X ∈ W, InLieHpk k r X) :
    dsigW (k := k) (r := r) σ W (a + b) = dsigW (k := k) (r := r) σ W a + dsigW (k := k) (r := r) σ W b := by sorry
