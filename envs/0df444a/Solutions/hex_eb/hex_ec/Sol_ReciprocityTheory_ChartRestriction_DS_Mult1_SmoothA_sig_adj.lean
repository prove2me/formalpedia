-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.sig_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:23:59.767572+00:00
-- url     : https://prove2.me/submissions/bfa2e142-b4f3-4049-ba75-711023d64cf1

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB
import Theorems.hex_66.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_mul
import Theorems.hex_5f.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_one
import Theorems.hex_c5.hex_fb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_sig_inner
import Theorems.hex_a1.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SmoothA_gv_inv_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {X : SigData k r}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution {g : Mat k r} (hg : g ∈ GV k r) (u v : X.Hs) : ⟪u, X.σ g v⟫_ℂ = ⟪X.σ g⁻¹ u, v⟫_ℂ := by
  have h1 : X.σ g (X.σ g⁻¹ u) = u := by
    rw [← sig_mul hg (gv_inv_mem hg), gv_mul_inv hg, sig_one]
  calc ⟪u, X.σ g v⟫_ℂ = ⟪X.σ g (X.σ g⁻¹ u), X.σ g v⟫_ℂ := by rw [h1]
    _ = ⟪X.σ g⁻¹ u, v⟫_ℂ := sig_inner hg _ _
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
