-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_continuedRegCarlsonResolvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:44:52.851623+00:00
-- url     : https://prove2.me/submissions/9af19a8d-fa51-4e46-a39e-66bf3870b277

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (ι → ℂ) × (ℂ × (ι → ℂ)) =>
        continuedRegCarlsonResolvent n p.1 p.2.2 p.2.1)
      (univ ×ˢ carlsonResolventDomain) := by
  intro p hp
  have he : AnalyticAt ℂ (fun q : (ι → ℂ) × (ℂ × (ι → ℂ)) =>
      (q.1, fun i : Option ι => i.elim q.2.1 q.2.2)) p := by
    apply analyticAt_fst.prod
    apply analyticAt_pi_iff.mpr
    intro i
    cases i with
    | none => exact analyticAt_fst.comp_of_eq analyticAt_snd rfl
    | some i =>
      exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt p.2.2).comp_of_eq
        (analyticAt_snd.comp_of_eq analyticAt_snd rfl) rfl
  exact ((exists_joint_regCarlsonResolvent (ι := ι) n).choose_spec.1
    (p.1, fun i => i.elim p.2.1 p.2.2) ⟨mem_univ _, hp.2⟩).comp_of_eq he rfl
end DirichletTransform
