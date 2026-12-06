-- Prove2me | solution 2 for Formalism.L2.KerInert.ISd.rep_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:43:32.527531+00:00
-- url     : https://prove2.me/submissions/25ec6e95-12d8-4575-9ef4-dd25f8f17dae

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_a1.hex_ff.Thm_Formalism_L2_KerInert_ISd_good_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
variable {lam T}
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution {Pt : VC D N N' → Prop} {F G : VC D N N' → ℂ} {a : ℂ} (ha : Good lam a)
    (h : Rep lam T Pt F G) : Rep lam T Pt (fun z => a * F z) G := by
  obtain ⟨m, c, s, hc, hs, rfl⟩ := h
  refine ⟨m, fun k => a * c k, s, fun k => good_mul lam ha (hc k), hs, ?_⟩
  funext z
  show a * ∑ k, c k * U D T (s k) G z = ∑ k, a * c k * U D T (s k) G z
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring
end Formalism.L2.KerInert.ISd
