-- Prove2me | Theorems.hex_46.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Down_ScaleMoveB_dsigW_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB.dsigW_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:49:31.464718+00:00
-- url     : https://prove2.me/theorems/4691ab21-054e-59a2-975f-ddcd9ef0830f
-- title:
--   Scale Move B: dsig W conj
-- statement:
--   The Scale Move B construction uses the dsig W conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JScaleMoveB.lean#L84-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/JScaleMoveB.lean#L84-L92

import Definitions.hex_f9.hex_a4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_BesselIsometryScalar
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_e9.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JScaleMoveB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Down.ScaleMoveB.dsigW_conj {σ : Mat k r → (H →L[ℂ] H)} (hσ : Formalism.MainNotions.S.IsURepOn (GV k r) σ) {t : Mat k r}
    (ht : t ∈ GV k r) : ∀ (ws : List (Mat k r)), (∀ X ∈ ws, Formalism.MainNotions.S.InLieHpk k r X) → ∀ u : H,
    Formalism.MainNotions.S.dsigW (k := k) (r := r) σ ws (σ t u) =
      σ t (Formalism.MainNotions.S.dsigW (k := k) (r := r) σ (ws.map fun X => t⁻¹ * X * t) u)
  := by sorry
