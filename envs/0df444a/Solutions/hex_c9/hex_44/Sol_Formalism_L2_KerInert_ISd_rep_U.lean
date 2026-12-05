-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.rep_U
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:57:37.88497+00:00
-- url     : https://prove2.me/submissions/c0ab69fe-f3a2-493b-aa8d-6fda343828c5

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_cd.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_U
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul
import Theorems.hex_1d.hex_ec.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_sum
import Theorems.hex_a1.hex_ff.Thm_Formalism_L2_KerInert_ISd_good_mul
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
theorem solution {Pt Pt' : VC D N N' → Prop} {F G : VC D N N' → ℂ} (x : VC D N N') (h : Rep lam T Pt F G)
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
