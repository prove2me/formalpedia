-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.AwayPf.tg_poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:22:49.968462+00:00
-- url     : https://prove2.me/submissions/76a58c18-282e-48b0-9361-7deeb0ecf8d8

import Definitions.hex_06.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInA
import Definitions.hex_b0.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayInB
import Theorems.hex_1d.hex_41.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_tg_eval
import Theorems.hex_e1.hex_b6.Thm_PositivityTheory_Rg_Sw_Glob_AwayPf_tg_vC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate SchwartzMap
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.AwayPf
variable {T : Type} [Fintype T] [DecidableEq T] {m n : ℕ} (τ : T)
namespace PositivityTheory.Rg.Sw.Glob.AwayPf
theorem _root_.solution (p : MvPolynomial (T × Fin m × Fin n × Bool) ℂ) :
    (fun b : Bsp τ m n => MvPolynomial.eval (fun k => vC τ k b) p).HasTemperateGrowth :=
  tg_eval _ (tg_vC τ) p
end PositivityTheory.Rg.Sw.Glob.AwayPf
