-- Prove2me | solution 1 for SingularityLab.Geometry.LorentzSpacetimeC2.radialFamilyProps
-- status  : ACCEPTED   (prove)
-- author  : @He Wang
-- created : 2026-12-11T10:17:47.162784+00:00
-- url     : https://prove2.me/submissions/3f86204d-0922-4c7c-aff4-51f96b061ec6

import Mathlib
import Definitions.hex_c2.hex_04.Def_SingularityLab_C2Context_Geometry_Along
import Definitions.hex_a3.hex_2d.Def_SingularityLab_C2Context_Geometry_AlongODE
import Definitions.hex_c7.hex_88.Def_SingularityLab_C2Context_Geometry_C2AlongDefs
import Definitions.hex_6f.hex_ff.Def_SingularityLab_C2Context_Geometry_C2Chart
import Definitions.hex_40.hex_ca.Def_SingularityLab_C2Context_Geometry_C2ChartDefs
import Definitions.hex_5f.hex_b8.Def_SingularityLab_C2Context_Geometry_C2CompactBase
import Definitions.hex_22.hex_da.Def_SingularityLab_C2Context_Geometry_C2CompactProp
import Definitions.hex_4c.hex_96.Def_SingularityLab_C2Context_Geometry_C2Defs
import Definitions.hex_97.hex_fb.Def_SingularityLab_C2Context_Geometry_C2ExampleDefs
import Definitions.hex_45.hex_df.Def_SingularityLab_C2Context_Geometry_C2FlowDefs
import Definitions.hex_27.hex_2c.Def_SingularityLab_C2Context_Geometry_C2Geodesic
import Definitions.hex_b3.hex_bd.Def_SingularityLab_C2Context_Geometry_C2HalfDefs
import Definitions.hex_b6.hex_d9.Def_SingularityLab_C2Context_Geometry_C2Metric
import Definitions.hex_12.hex_fe.Def_SingularityLab_C2Context_Geometry_C2RadialDefs
import Definitions.hex_f1.hex_67.Def_SingularityLab_C2Context_Geometry_C2Spacetime
import Definitions.hex_45.hex_53.Def_SingularityLab_C2Context_Geometry_C2SpacetimeDefs
import Definitions.hex_53.hex_2d.Def_SingularityLab_C2Context_Geometry_C2TwoChartDefs
import Definitions.hex_ce.hex_b4.Def_SingularityLab_C2Context_Geometry_LeviCivita
import Definitions.hex_36.hex_22.Def_SingularityLab_C2Context_Geometry_Lorentz
import Definitions.hex_f9.hex_9c.Def_SingularityLab_C2Context_Geometry_Minkowski
import Definitions.hex_14.hex_f8.Def_SingularityLab_C2Context_Geometry_Spacetime
import Definitions.hex_f9.hex_90.Def_SingularityLab_C2Context_MatrixODE_Riccati
import Definitions.hex_f4.hex_21.Def_SingularityLab_C2ProofContext_Analysis_C1FlowVar
import Definitions.hex_30.hex_f5.Def_SingularityLab_C2ProofContext_Geometry_Along
import Definitions.hex_32.hex_68.Def_SingularityLab_C2ProofContext_Geometry_C2Along
import Definitions.hex_7d.hex_54.Def_SingularityLab_C2ProofContext_Geometry_C2AlongDefs
import Definitions.hex_68.hex_64.Def_SingularityLab_C2ProofContext_Geometry_C2AlongLocal
import Definitions.hex_68.hex_dd.Def_SingularityLab_C2ProofContext_Geometry_C2CompactProp
import Definitions.hex_36.hex_e9.Def_SingularityLab_C2ProofContext_Geometry_C2FlowDefs
import Definitions.hex_2c.hex_2c.Def_SingularityLab_C2ProofContext_Geometry_C2RadialDefs
import Definitions.hex_31.hex_eb.Def_SingularityLab_C2ProofContext_Geometry_C2RadialFamily
import Definitions.hex_55.hex_14.Def_SingularityLab_C2ProofContext_Geometry_C2Spacetime
import Definitions.hex_e4.hex_04.Def_SingularityLab_C2ProofContext_Geometry_ChartChange
import Definitions.hex_54.hex_6b.Def_SingularityLab_C2ProofContext_Geometry_Curvature
import Definitions.hex_c9.hex_8a.Def_SingularityLab_C2ProofContext_Geometry_Curve
import Definitions.hex_99.hex_a3.Def_SingularityLab_C2ProofContext_Geometry_Frame
import Definitions.hex_27.hex_4b.Def_SingularityLab_C2ProofContext_Geometry_LeviCivita
import Definitions.hex_f7.hex_32.Def_SingularityLab_C2ProofContext_Geometry_Lorentz
import Definitions.hex_a7.hex_bd.Def_SingularityLab_C2ProofContext_Geometry_SG22Spec
import Definitions.hex_64.hex_6c.Def_SingularityLab_C2ProofContext_Geometry_SG23Spec
import Definitions.hex_18.hex_93.Def_SingularityLab_C2ProofContext_Geometry_Spacetime
import Definitions.hex_2e.hex_21.Def_SingularityLab_C2ProofContext_MatrixODE_Amplitude
import Definitions.hex_16.hex_7f.Def_SingularityLab_C2ProofContext_MatrixODE_Calculus
import Definitions.hex_71.hex_00.Def_SingularityLab_C2ProofContext_MatrixODE_IndexForm
import Definitions.hex_e1.hex_58.Def_SingularityLab_C2ProofContext_MatrixODE_Riccati
import Theorems.hex_7f.hex_f8.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_continuousAt
import Theorems.hex_f3.hex_4f.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_LocRep_read
import Theorems.hex_05.hex_87.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_contDiffAt_radialZeta
import Theorems.hex_f6.hex_54.Thm_SingularityLab_Geometry_LorentzSpacetimeC2_radial_local

namespace SingularityLab
end SingularityLab
namespace SingularityLab.Analysis
end SingularityLab.Analysis
namespace SingularityLab.Geometry
end SingularityLab.Geometry
namespace SingularityLab.MatrixODE
end SingularityLab.MatrixODE
namespace SingularityLab.Scalar
end SingularityLab.Scalar
namespace SingularityLab.Analysis.LocalFlowData
end SingularityLab.Analysis.LocalFlowData
namespace SingularityLab.Geometry.HalfSpace
end SingularityLab.Geometry.HalfSpace
namespace SingularityLab.Geometry.IsLorentzian
end SingularityLab.Geometry.IsLorentzian
namespace SingularityLab.Geometry.LorentzMetric
end SingularityLab.Geometry.LorentzMetric
namespace SingularityLab.Geometry.LorentzMetricC2
end SingularityLab.Geometry.LorentzMetricC2
namespace SingularityLab.Geometry.LorentzSpacetime
end SingularityLab.Geometry.LorentzSpacetime
namespace SingularityLab.Geometry.LorentzSpacetimeC2
end SingularityLab.Geometry.LorentzSpacetimeC2
namespace SingularityLab.Geometry.Minkowski
end SingularityLab.Geometry.Minkowski
namespace SingularityLab.Geometry.SG22Spec
end SingularityLab.Geometry.SG22Spec
namespace SingularityLab.Geometry.SG23Spec
end SingularityLab.Geometry.SG23Spec
namespace SingularityLab.Geometry.StrictC2
end SingularityLab.Geometry.StrictC2
namespace SingularityLab.Geometry.TwoChart
end SingularityLab.Geometry.TwoChart
namespace SingularityLab.MatrixODE.HasMDerivAt
end SingularityLab.MatrixODE.HasMDerivAt
namespace SingularityLab.MatrixODE.HasVDerivAt
end SingularityLab.MatrixODE.HasVDerivAt
namespace SingularityLab.Geometry.LorentzMetric.ChartMap
end SingularityLab.Geometry.LorentzMetric.ChartMap
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch
namespace SingularityLab.Geometry.LorentzMetric.IsFocalTensor
end SingularityLab.Geometry.LorentzMetric.IsFocalTensor
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesic
end SingularityLab.Geometry.LorentzMetric.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
end SingularityLab.Geometry.LorentzMetric.IsGeodesicVariation
namespace SingularityLab.Geometry.LorentzMetric.IsJacobiField
end SingularityLab.Geometry.LorentzMetric.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetric.IsNullFrame
end SingularityLab.Geometry.LorentzMetric.IsNullFrame
namespace SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
end SingularityLab.Geometry.LorentzMetric.IsTimelikeFrame
namespace SingularityLab.Geometry.LorentzMetric.mk
end SingularityLab.Geometry.LorentzMetric.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3
namespace SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
end SingularityLab.Geometry.LorentzMetricC2.IsC1PhaseFlow
namespace SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
end SingularityLab.Geometry.LorentzMetricC2.IsGeodesic
namespace SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
end SingularityLab.Geometry.LorentzMetricC2.IsJacobiField
namespace SingularityLab.Geometry.LorentzMetricC2.mk
end SingularityLab.Geometry.LorentzMetricC2.mk
namespace SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetime.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetime.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetime.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetime.JacobiAt
end SingularityLab.Geometry.LorentzSpacetime.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetime.ParallelAt
end SingularityLab.Geometry.LorentzSpacetime.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetime.mk
end SingularityLab.Geometry.LorentzSpacetime.mk
namespace SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
end SingularityLab.Geometry.LorentzSpacetimeC2.AlongDiffAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsJacobiAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsNullFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsParallelAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
end SingularityLab.Geometry.LorentzSpacetimeC2.IsSpacetimeGeodesic
namespace SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
end SingularityLab.Geometry.LorentzSpacetimeC2.IsTimelikeFrameAlong
namespace SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
end SingularityLab.Geometry.LorentzSpacetimeC2.JacobiAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
end SingularityLab.Geometry.LorentzSpacetimeC2.LocRep
namespace SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
end SingularityLab.Geometry.LorentzSpacetimeC2.ParallelAt
namespace SingularityLab.Geometry.LorentzSpacetimeC2.mk
end SingularityLab.Geometry.LorentzSpacetimeC2.mk
namespace SingularityLab.Geometry.TwoChart.Carrier
end SingularityLab.Geometry.TwoChart.Carrier
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
end SingularityLab.Geometry.LorentzMetric.ChartMap.fderiv_pullback_g
namespace SingularityLab.Geometry.LorentzMetric.ChartMap.mk
end SingularityLab.Geometry.LorentzMetric.ChartMap.mk
namespace SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
end SingularityLab.Geometry.LorentzMetric.HypersurfacePatch.mk
namespace SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
end SingularityLab.Geometry.LorentzMetricC2.ChartMapC3.mk
namespace SingularityLab.Geometry.TwoChart.Carrier.mk
end SingularityLab.Geometry.TwoChart.Carrier.mk

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace LorentzMetricC2

variable {M : LorentzMetricC2 E}





end LorentzMetricC2

variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)









private theorem maxGeo_spec (p : X) (v : E) (t₀ : ℝ) :
    t₀ ∈ S.maxDom p v t₀ ∧ S.maxGeo p v t₀ t₀ = p ∧ vel (E := E) (S.maxGeo p v t₀) t₀ = v ∧
    S.IsMaximalSpacetimeGeodesic (S.maxGeo p v t₀) (S.maxDom p v t₀) ∧
    ∀ (γ' : ℝ → X) (J : Set ℝ), S.IsSpacetimeGeodesic γ' J → t₀ ∈ J → γ' t₀ = p →
      vel (E := E) γ' t₀ = v → J ⊆ S.maxDom p v t₀ ∧ EqOn γ' (S.maxGeo p v t₀) J :=
  (Classical.choose_spec (Classical.choose_spec (S.exists_maximal_spacetimeGeodesic p v t₀))).2





end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X) (e₀ : OpenPartialHomeomorph X E) (t₀ : ℝ)







variable {S e₀ t₀}







private theorem LocRep.mem_dom {t₁ : ℝ} {z₁ : E × E} (h : S.LocRep e₀ t₀ t₁ z₁) :
    t₁ ∈ S.domC e₀ t₀ z₁ := by
  obtain ⟨e, he, t₂, ε, W, Ψ, U, w, hΨ, ht₁, hU, hz₁, hw, hwW, hrep⟩ := h
  exact (hrep z₁ hz₁).1 ht₁



















end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)

/-- The SG-22 family in chart `e` at the initial phase `radialZeta e γ V t` is the radial curve. -/
private theorem famC_radialZeta {e : OpenPartialHomeomorph X E} (he : e ∈ atlas E X) {γ : ℝ → X}
    {V : ℝ → E} {t : ℝ} (ht : γ t ∈ e.source) :
    S.famC e 0 (radialZeta e γ V t) = S.radialCurve γ V t ∧
      S.domC e 0 (radialZeta e γ V t) = S.radialDom γ V t := by
  have hx : e.symm (e (γ t)) = γ t := e.left_inv ht
  have hv : trD e (chartAt E (γ t)) (γ t) (rep e γ V t) = V t :=
    trD_inv (chart_mem_atlas E (γ t)) he (mem_chart_source E (γ t)) ht (V t)
  refine ⟨?_, ?_⟩
  · funext s
    simp only [famC, radialZeta, radialCurve, radialVar]
    rw [hx, hv]
  · simp only [domC, radialZeta, radialDom]
    rw [hx, hv]












end LorentzSpacetimeC2

end SingularityLab.Geometry

end

section




set_option maxSynthPendingDepth 2
set_option linter.unusedSectionVars false

namespace SingularityLab.Geometry

open ContinuousLinearMap Filter Topology Set Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]



variable {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace E X] [HasGroupoid X (contDiffGroupoid (⊤ : ℕ∞) (modelWithCornersSelf ℝ E))]



/-- Phase readings depend only on the curve. -/
private theorem phaseRead_congr_fun {P P' : Type*} (e' : OpenPartialHomeomorph X E) {C : P → ℝ → X}
    {C' : P' → ℝ → X} {q : P} {q' : P'} (h : C q = C' q') (t : ℝ) :
    phaseRead e' C q t = phaseRead e' C' q' t := by
  simp only [phaseRead, h]

namespace LorentzSpacetimeC2

variable (S : LorentzSpacetimeC2 E X)



variable {S}



section Box

variable {γ : ℝ → X} {I : Set ℝ} {V : ℝ → E} {η L R : ℝ}

private theorem eventually_famC_eq (hγ : S.IsSpacetimeGeodesic γ I) {e : OpenPartialHomeomorph X E}
    (he : e ∈ atlas E X) {t : ℝ} (htI : t ∈ I) (hte : γ t ∈ e.source) :
    ∀ᶠ t' in 𝓝 t, γ t' ∈ e.source ∧
      S.famC e 0 (radialZeta e γ V t') = S.radialCurve γ V t' := by
  filter_upwards [eventually_mem_source (hγ.continuousAt S htI) hte] with t' ht'
  exact ⟨ht', (S.famC_radialZeta (V := V) he ht').1⟩

/-- **§3 items 1–3** on a common `LocRep` box. -/
private theorem __p2m_sourceProof_b0a0d0cbab352ca4 (hγ : S.IsSpacetimeGeodesic γ I) (hV : C1Along γ V I) (hη : 0 < η)
    (hLR : Icc L R ⊆ I) (hbox : S.RadialBox γ V η L R) :
    SG23Spec.RadialFamilyProps S γ V η L R := by
  have hIoo : Ioo L R ⊆ Icc L R := Ioo_subset_Icc_self
  -- continuity at every box point, joint `C¹` readings
  have hcont : ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R,
      ContinuousAt (fun q : ℝ × ℝ => S.radialVar γ V q.1 q.2) p := by
    intro p hp
    obtain ⟨e, he, hte, hL⟩ := hbox p.1 hp.1 p.2 (hIoo hp.2)
    have htI := hLR (hIoo hp.2)
    have hζ : ContinuousAt (radialZeta e γ V) p.2 :=
      (S.contDiffAt_radialZeta hγ hV he htI hte).continuousAt
    have hc1 := hL.continuousAt
    have hcomp : ContinuousAt (fun q : ℝ × ℝ => S.famC e 0 (radialZeta e γ V q.2) q.1) p :=
      hc1.comp (f := fun q : ℝ × ℝ => (q.1, radialZeta e γ V q.2))
        (continuousAt_fst.prodMk (hζ.comp continuousAt_snd))
    refine hcomp.congr ?_
    have hev := (continuousAt_snd (p := p)).tendsto.eventually
      (eventually_famC_eq (V := V) hγ he htI hte)
    filter_upwards [hev] with q hq
    rw [hq.2]; rfl
  have hread : ∀ (e' : OpenPartialHomeomorph X E), e' ∈ atlas E X →
      ∀ p ∈ Ioo (-η) η ×ˢ Ioo L R, S.radialVar γ V p.1 p.2 ∈ e'.source →
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phaseRead e' (S.radialCurve γ V) q.2 q.1) p := by
    intro e' he' p hp hsrc
    obtain ⟨e, he, hte, hL⟩ := hbox p.1 hp.1 p.2 (hIoo hp.2)
    have htI := hLR (hIoo hp.2)
    have hs' : S.famC e 0 (radialZeta e γ V p.2) p.1 ∈ e'.source := by
      rw [(S.famC_radialZeta (V := V) he hte).1]; exact hsrc
    have h1 := hL.read he' hs'
    have hf : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (q.1, radialZeta e γ V q.2)) p :=
      contDiffAt_fst.prodMk ((S.contDiffAt_radialZeta hγ hV he htI hte).comp p contDiffAt_snd)
    have h2 := h1.comp (f := fun q : ℝ × ℝ => (q.1, radialZeta e γ V q.2)) p hf
    refine h2.congr_of_eventuallyEq ?_
    have hev := (continuousAt_snd (p := p)).tendsto.eventually
      (eventually_famC_eq (V := V) hγ he htI hte)
    filter_upwards [hev] with q hq
    exact (phaseRead_congr_fun e' hq.2.symm q.1)
  refine ⟨fun t ht => ?_, fun p hp => (hcont p hp).continuousWithinAt, hread,
    fun s hs t ht => ?_, fun e he t₁ ht₁ hte => ?_, fun s hs t ht => ?_⟩
  · obtain ⟨-, hγ0, hv0, hmax, -⟩ := S.maxGeo_spec (γ t) (V t) 0
    have hsub : Ioo (-η) η ⊆ S.radialDom γ V t := fun s hs => by
      obtain ⟨e, he, hte, hL⟩ := hbox s hs t (hIoo ht)
      have := hL.mem_dom
      rwa [(S.famC_radialZeta (V := V) he hte).2] at this
    exact ⟨hsub, hmax.1, hmax.1.congr_mono S isOpen_Ioo isPreconnected_Ioo
      ⟨0, by constructor <;> linarith⟩ hsub (fun _ _ => rfl), hγ0, hv0⟩
  · have hp : ((s, t) : ℝ × ℝ) ∈ Ioo (-η) η ×ˢ Ioo L R := ⟨hs, ht⟩
    refine ⟨(hcont (s, t) hp).comp (f := fun r : ℝ => ((s, r) : ℝ × ℝ))
      (continuousAt_const.prodMk continuousAt_id), ?_⟩
    have h3 := hread (chartAt E (S.radialVar γ V s t)) (chart_mem_atlas E _) (s, t) hp
      (mem_chart_source E _)
    have h4 := (contDiffAt_fst.comp _ h3).comp (f := fun r : ℝ => ((s, r) : ℝ × ℝ)) t
      (contDiffAt_const.prodMk contDiffAt_id)
    exact h4
  · have htI := hLR (hIoo ht₁)
    refine ⟨S.contDiffAt_radialZeta hγ hV he htI hte, ?_⟩
    obtain ⟨ε, ρ, W, Φ, hΦ, hρ, hloc⟩ := S.radial_local hγ hV he htI hte
    exact ⟨ε, ρ, W, Φ, hΦ, hρ, fun t ht => ⟨(hloc t ht).1, (hloc t ht).2.1,
      fun s hs => ((hloc t ht).2.2 s hs).1⟩⟩
  · obtain ⟨e, he, hte, hL⟩ := hbox s hs t (hIoo ht)
    exact ⟨e, he, hte, hL, fun t' ht' => (S.famC_radialZeta (V := V) he ht').1⟩





end Box

end LorentzSpacetimeC2

end SingularityLab.Geometry

end

-- The complete source proof above determines this closed type.
theorem solution : type_of% (@SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_b0a0d0cbab352ca4) := @SingularityLab.Geometry.LorentzSpacetimeC2.__p2m_sourceProof_b0a0d0cbab352ca4
