-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymC.emb_Tg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:23:55.572581+00:00
-- url     : https://prove2.me/submissions/416b3851-ecf6-4586-b77a-c2b5dc794342

import Definitions.hex_8d.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_LabApply
import Definitions.hex_8a.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_PiInvApply
import Theorems.hex_c4.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymC_Tg_Tg
import Theorems.hex_7c.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymC_meas_Tg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
  ReciprocityTheory.ChartRestriction.DS.Mult1.SymB
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
theorem _root_.solution (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hE : IsUnit (embWb k r γ).det) :
    MeasurableEmbedding (Tg (k := k) (r := r) γ) :=
  (mEquiv (Tg γ) (Tg γ) (meas_Tg γ) (meas_Tg γ) (Tg_Tg γ hE) (Tg_Tg γ hE)).measurableEmbedding
end ReciprocityTheory.ChartRestriction.DS.Mult1.SymC
