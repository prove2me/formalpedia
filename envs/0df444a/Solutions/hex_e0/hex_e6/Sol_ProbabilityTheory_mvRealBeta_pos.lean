-- Prove2me | solution 1 for ProbabilityTheory.mvRealBeta_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:04.201053+00:00
-- url     : https://prove2.me/submissions/05a69eee-b6bc-4237-b4b1-9ff4c0749fbc

module
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open ProbabilityTheory
open Real
open scoped Classical
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution [Nonempty ι] {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    0 < mvRealBeta b := by
  refine div_pos (Finset.prod_pos fun i _ => Gamma_pos_of_pos (hb i)) ?_
  exact Gamma_pos_of_pos (Finset.sum_pos (fun i _ => hb i) Finset.univ_nonempty)
end ProbabilityTheory
