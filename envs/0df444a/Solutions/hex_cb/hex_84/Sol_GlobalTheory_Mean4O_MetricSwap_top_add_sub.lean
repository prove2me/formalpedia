-- Prove2me | solution 1 for GlobalTheory.Mean4O.MetricSwap.top_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:22:24.280437+00:00
-- url     : https://prove2.me/submissions/955a8899-5e0e-494b-be82-289df432282e

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FRSubEqTopSub
import Theorems.hex_fb.hex_a7.Thm_GlobalTheory_Mean4O_MetricSwap_num_piece_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.MetricSwap
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
namespace GlobalTheory.Mean4O.MetricSwap
theorem _root_.solution {e : ℕ} {M : Man e} (K K' : Calc M) (v : K.V) (v' : K'.V) (g : M.Fun) (hg : M.Smooth g)
    (hv : ∀ σ, LeviEq (M.A σ) (K.c1 v σ) (K'.c1 v' σ)) :
    K.top (v + K.ar g) - K.top v = K'.top (v' + K'.ar g) - K'.top v' := by
  unfold Calc.top
  have e1 : (fun _ : Fin (e + 1) => v + K.ar g) = (fun _ => K.ar g) + (fun _ => v) := by
    funext k; exact add_comm _ _
  have e2 : (fun _ : Fin (e + 1) => v' + K'.ar g) = (fun _ => K'.ar g) + (fun _ => v') := by
    funext k; exact add_comm _ _
  rw [e1, e2, K.num.map_add_univ, K'.num.map_add_univ,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    Finset.piecewise_empty, Finset.piecewise_empty]
  have hs : ∑ S ∈ (Finset.univ : Finset (Finset (Fin (e + 1)))).erase ∅, K.num (S.piecewise (fun _ => K.ar g) (fun _ => v)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (e + 1)))).erase ∅, K'.num (S.piecewise (fun _ => K'.ar g) (fun _ => v')) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hS)
    exact num_piece_eq K K' v v' g hg hv S i hi
  rw [hs]
  ring
end GlobalTheory.Mean4O.MetricSwap
