-- Prove2me | solution 2 for Formalism.L2.KerInert.ISd.rep_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:44:59.35079+00:00
-- url     : https://prove2.me/submissions/8ddacd43-510d-4d22-866e-ef2ca00d6ef2

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_a1.hex_ff.Thm_Formalism_L2_KerInert_ISd_good_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_cd.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_U
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul
import Theorems.hex_1d.hex_ec.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_sum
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
theorem _root_.solution {Pt Pt' : VC D N N' → Prop} {F G : VC D N N' → ℂ} (x : VC D N N') (h : Rep lam T Pt F G)
    (hx : ∀ y, Pt y → Good lam (IO.cf T x y) ∧ Pt' (x + y)) : Rep lam T Pt' (U D T x F) G := by
  obtain ⟨m, c, s, hc, hs, rfl⟩ := h
  refine ⟨m, fun k => c k * IO.cf T x (s k), fun k => x + s k,
    fun k => good_mul lam (hc k) (hx _ (hs k)).1, fun k => (hx _ (hs k)).2, ?_⟩
  funext z
  have e := IO.U_sum T x (fun k w => c k * U D T (s k) G w) z
  refine e.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [IO.U_smul, IO.U_U]
  ring
end Formalism.L2.KerInert.ISd
