-- Prove2me | solution 1 for Noba2021.barrier_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:27:39.145575+00:00
-- url     : https://prove2.me/submissions/daaa60ff-6d59-4d83-a43a-aab802a01360

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_03.hex_f2.Thm_Noba2021_Bridges_policyBarrierPathBundle
import Theorems.hex_ab.hex_56.Thm_Noba2021_Bridges_nestedBandWorkloadComparison
import Theorems.hex_66.hex_0c.Thm_Noba2021_Bridges_nestedBandRegulatorIncrements
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (a b x : ℝ) (ha : Eligible M a) (hab : a < b) :
    let π := barrier M a x
    let ρ := barrier M b x
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω - ρ.L t ω) ∧
      Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, 0 ≤ reserve M x ρ t ω - reserve M x π t ω ∧
        reserve M x ρ t ω - reserve M x π t ω ≤ b-a := by
  dsimp only
  have ha0 : 0 ≤ a := ha.elim (fun h => h.le) (fun h => h.1.symm ▸ le_rfl)
  have hb : 0 < b := ha0.trans_lt hab
  have hπ := (Noba2021.reflection_exists P F M a x ha).1
  have hρ := (Noba2021.reflection_exists P F M b x (Or.inl hb)).1
  filter_upwards [hπ.1.2.2,hρ.1.2.2,hπ.2,hρ.2,M.levy.cadlag_ae] with ω p q rp rq hX
  let Z : ℝ≥0 → ℝ := fun t => x + M.X t ω
  let Y : ℝ → ℝ := fun t => if t < 0 then 0 else Z t.toNNReal
  obtain ⟨U,L,hU0,hL0,hUL,hb₁,hUs,hLs,_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Z _ _ a ha0 p.1 p.2.1 p.2.2.1 p.2.2.2.1
      p.2.2.2.2.1 p.2.2.2.2.2 rp.1 rp.2.1 rp.2.2.1 rp.2.2.2
  obtain ⟨U',L',hU0',hL0',hUL',hb₂,hUs',hLs',_⟩ :=
    Noba2021.Bridges.policyBarrierPathBundle Z _ _ b hb.le q.1 q.2.1 q.2.2.1 q.2.2.2.1
      q.2.2.2.2.1 q.2.2.2.2.2 rq.1 rq.2.1 rq.2.2.1 rq.2.2.2
  have hpath := Noba2021.Bridges.initialAtomPathHyp (fun t => M.X t ω) hX x b hb
  have hn : (-1:ℝ) < 0 := by norm_num
  have hg (t : ℝ) (ht : 0 ≤ t) := Noba2021.Bridges.nestedBandWorkloadComparison
    Y a b (-1) hab.le U L U' L' (hU0 _ hn) (hL0 _ hn) (hU0' _ hn) (hL0' _ hn)
    hb₁ hb₂ hUs hUs' hLs hLs' t (hn.le.trans ht)
  have hc (s t : ℝ≥0) (hst : s ≤ t) : U' t-U' s ≤ U t-U s ∧ L' t-L' s ≤ L t-L s :=
    Noba2021.Bridges.nestedBandRegulatorIncrements Y a b hb hpath.rc hpath.ll
      U L U' L' hb₁ hb₂ hUs hUs' hLs hLs' (s:ℝ) (t:ℝ) s.coe_nonneg
      (by exact_mod_cast hst) (hg _ s.coe_nonneg)
  refine ⟨?_,?_,?_⟩
  · intro s t hst
    have hh := (hc s t hst).1
    rw [(hUL' t).1,(hUL' s).1,(hUL t).1,(hUL s).1] at hh
    linarith
  · intro s t hst
    have hh := (hc s t hst).2
    rw [(hUL' t).2,(hUL' s).2,(hUL t).2,(hUL s).2] at hh
    linarith
  · intro t
    have h := hg (t:ℝ) t.coe_nonneg
    simpa only [Y,Z,not_lt.mpr t.coe_nonneg,if_false,Real.toNNReal_coe,
      (hUL t).1,(hUL t).2,(hUL' t).1,(hUL' t).2,reserve] using h
