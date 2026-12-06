-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_of_continuous_representative
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:16:29.420765+00:00
-- url     : https://prove2.me/submissions/93d4be7e-0dac-4456-8936-7b31922435c6

import Mathlib
import Definitions.hex_bb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOfContinuousRepresentative
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspidalOfContinuousRepresentativeStatement
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_AutFunCompare_GQ_eq
import Theorems.hex_0f.hex_c0.Thm_GlobalTheory_AutFunCompare_NI_eq
import Theorems.hex_f1.hex_29.Thm_GlobalTheory_AutFunCompare_isIsotropic_iff
import Theorems.hex_aa.hex_b1.Thm_GlobalTheory_AutFunCompare_unipRad_cocompact
import Theorems.hex_02.hex_65.Thm_GlobalTheory_Cusp_Cocompact_constTermOn_eq_zero_iff
import Theorems.hex_0e.hex_79.Thm_GlobalTheory_Cusp_Cocompact_continuous_constTermOn
import Theorems.hex_f3.hex_a6.Thm_GlobalTheory_Cusp_Cocompact_isProbabilityMeasure
import Theorems.hex_12.hex_e4.Thm_GlobalTheory_Cusp_IsoFlag_unip_single
import Theorems.hex_fd.hex_ff.Thm_GlobalTheory_CuspAE_exists_compact_bound
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_CuspAE_exists_setIntegral_norm_le
import Theorems.hex_80.hex_11.Thm_GlobalTheory_CuspAE_integrable_prod
import Theorems.hex_d7.hex_9a.Thm_GlobalTheory_CuspAE_locallyIntegrable_constTermOn
import Theorems.hex_7c.hex_fa.Thm_GlobalTheory_CuspAE_locallyIntegrable_lift
import Theorems.hex_1d.hex_27.Thm_GlobalTheory_CuspAE_setIntegral_constTermOn
import Theorems.hex_da.hex_52.Thm_GlobalTheory_FundDomDiscrete_exists_measurable_section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Quotient
variable {G : Type*} [Group G] (Γ : Subgroup G)
variable {Γ}
end Quotient
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Doubling GlobalTheory.OpTrace
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act unipRad parab)
open GlobalTheory.AutFunCompare (vecOf colSpan repr_vecOf)
open scoped TensorProduct ComplexConjugate InnerProductSpace
namespace GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
section Const
variable {𝔉 : IsoFlag V} {φ : GA D V → ℂ}
end Const
end GlobalTheory.Cusp
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Doubling GlobalTheory.OpTrace
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act unipRad parab)
open GlobalTheory.AutFunCompare (vecOf colSpan repr_vecOf)
open scoped TensorProduct ComplexConjugate InnerProductSpace
namespace GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
section Groups
variable (𝔉 : IsoFlag V)
variable {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
end Groups
end GlobalTheory.Cusp
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Doubling GlobalTheory.OpTrace
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act unipRad parab)
open GlobalTheory.AutFunCompare (vecOf colSpan repr_vecOf)
open scoped TensorProduct ComplexConjugate InnerProductSpace
namespace GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
section Const
variable {𝔉 : IsoFlag V} {φ : GA D V → ℂ}
end Const
end GlobalTheory.Cusp
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Filter Set GlobalTheory.OpTrace
open scoped InnerProductSpace ENNReal Topology Pointwise symmDiff ComplexConjugate
noncomputable section
namespace GlobalTheory.AutomorphicL2Unitary
section Measure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]
variable {Γ} {μ : Measure G} {𝓕 : Set G}
variable [μ.IsMulLeftInvariant]
end Measure
end GlobalTheory.AutomorphicL2Unitary
end
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
namespace GlobalTheory.CuspAE
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ]
  {μ : Measure G} [μ.IsHaarMeasure] {φ : G → ℂ} {S : Set G}
variable [LocallyCompactSpace N]
variable [μ.IsMulRightInvariant]
theorem continuous_setIntegral_constTermOn (hc : Cocompact Γ N) (hS : IsCompact S) :
    Continuous fun F : L2 Γ μ => ∫ y in S, constTermOn Γ N (lift Γ F) y ∂μ := by
  have := hc.isProbabilityMeasure
  obtain ⟨C, hC, h⟩ := exists_compact_bound (μ := μ) hc hS
  obtain ⟨c, hb⟩ := exists_setIntegral_norm_le (Γ := Γ) (μ := μ) hC
  have hm : ∀ F : L2 Γ μ, StronglyMeasurable (lift Γ F) := fun F =>
    (Lp.stronglyMeasurable F).comp_measurable measurable_mk
  refine (LipschitzWith.of_dist_le' (K := c) fun F F' => ?_).continuous
  have hp := fun F : L2 Γ μ =>
    (integrable_prod hc (leftInv_lift F) (hm F) (locallyIntegrable_lift F) hS).integral_prod_left
  have h' := fun F : L2 Γ μ => h _ (leftInv_lift F) (locallyIntegrable_lift F)
  simp only [setIntegral_constTermOn hc (leftInv_lift _) (hm _) (locallyIntegrable_lift _) hS, dist_eq_norm]
  rw [← integral_sub (hp F) (hp F')]
  refine (norm_integral_le_of_norm_le_const (C := c * ‖F - F'‖) (.of_forall fun q => ?_)).trans (by simp)
  rw [← integral_sub (h' F q.out).1 (h' F' q.out).1]
  refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) ((h' (F - F') q.out).2.trans (hb _)))
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [(measurePreserving_mul_left μ ((q.out : N) : G)).quasiMeasurePreserving.ae
    (ae_quotMeasure_iff.1 (Lp.coeFn_sub F F'))] with y hy
  exact congrArg norm hy.symm
end General
end GlobalTheory.CuspAE
end
section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp
open scoped ENNReal Pointwise InnerProductSpace ComplexConjugate
namespace GlobalTheory.CuspAE
section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {Γ N : Subgroup G} [DiscreteTopology Γ]
  {μ : Measure G} [μ.IsHaarMeasure] {φ : G → ℂ} {S : Set G}
variable [LocallyCompactSpace N]
variable [μ.IsMulRightInvariant]
theorem constTermOn_ae_eq_zero (hc : Cocompact Γ N) {F : L2 Γ μ} (hF : F ∈ closure {F : L2 Γ μ |
    ∃ φ, Continuous φ ∧ LeftInv Γ φ ∧ constTermOn Γ N φ = 0 ∧ lift Γ F =ᵐ[μ] φ}) :
    constTermOn Γ N (lift Γ F) =ᵐ[μ] 0 := by
  have hm : ∀ F : L2 Γ μ, StronglyMeasurable (lift Γ F) := fun F =>
    (Lp.stronglyMeasurable F).comp_measurable measurable_mk
  refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero'
    (locallyIntegrable_constTermOn hc (leftInv_lift _) (hm F) (locallyIntegrable_lift F)) fun S hS => ?_
  refine closure_minimal ?_ (isClosed_eq (continuous_setIntegral_constTermOn hc hS) continuous_const) hF
  rintro F' ⟨φ, h1, h2, h3, h4⟩
  have h5 := setIntegral_constTermOn (μ := μ) hc h2 h1.stronglyMeasurable h1.locallyIntegrable hS
  rw [h3] at h5
  rw [mem_setOf_eq, setIntegral_constTermOn hc (leftInv_lift _) (hm _) (locallyIntegrable_lift _) hS]
  refine Eq.trans (integral_congr_ae (.of_forall fun q => integral_congr_ae (ae_restrict_of_ae ?_)))
    (h5.symm.trans (by simp))
  exact (measurePreserving_mul_left μ ((q.out : N) : G)).quasiMeasurePreserving.ae h4
end General
end GlobalTheory.CuspAE
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
namespace GlobalTheory.CuspRep
theorem isCuspFun_of_mem_L2cusp : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], ∀ F ∈ GlobalTheory.Cusp.L2cusp V μ, ∀ ψ : GA D V → ℂ, Continuous ψ → LeftInv (GQ V) ψ → lift (GQ V) F =ᵐ[μ] ψ → IsCuspFun V ψ := by
  intro D V μ _ _ F hF ψ hψc hψl hFψ
  refine (GlobalTheory.Cusp.isCuspFun_iff hψl).2 fun W hW => ?_
  have hc := GlobalTheory.Cusp.cocompact_single (D := D) hW
  have := hc.isProbabilityMeasure
  have hm : StronglyMeasurable (lift (GQ V) F) := (Lp.stronglyMeasurable F).comp_measurable measurable_mk
  have h1 : GlobalTheory.Cusp.constTermOn (GQ V) (GlobalTheory.Cusp.NA (.single hW)) (lift (GQ V) F) =ᵐ[μ] 0 := by
    refine GlobalTheory.CuspAE.constTermOn_ae_eq_zero hc (closure_mono ?_ hF)
    rintro F' ⟨φ, hφ, e⟩
    exact ⟨φ, hφ.1, hφ.2.1, (GlobalTheory.Cusp.isCuspFun_iff hφ.2.1).1 hφ.2.2 W hW, e⟩
  have hcont := hc.continuous_constTermOn hψl hψc
  have h2 : GlobalTheory.Cusp.constTermOn (GQ V) (GlobalTheory.Cusp.NA (.single hW)) ψ =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hcont.locallyIntegrable fun S hS => ?_
    rw [GlobalTheory.CuspAE.setIntegral_constTermOn hc hψl hψc.stronglyMeasurable hψc.locallyIntegrable hS]
    calc _ = ∫ q, ∫ y in S, lift (GQ V) F (((q.out : GlobalTheory.Cusp.NA (.single hW)) : GA D V) * y) ∂μ
            ∂GlobalTheory.Cusp.probMeasure (GQ V) (GlobalTheory.Cusp.NA (.single hW)) :=
          integral_congr_ae (.of_forall fun q => integral_congr_ae (ae_restrict_of_ae
            ((measurePreserving_mul_left μ ((q.out : GlobalTheory.Cusp.NA (.single hW)) : GA D V)).quasiMeasurePreserving.ae
              hFψ.symm)))
      _ = ∫ y in S, GlobalTheory.Cusp.constTermOn (GQ V) (GlobalTheory.Cusp.NA (.single hW)) (lift (GQ V) F) y ∂μ :=
          (GlobalTheory.CuspAE.setIntegral_constTermOn hc (leftInv_lift F) hm (GlobalTheory.CuspAE.locallyIntegrable_lift F) hS).symm
      _ = 0 := by rw [integral_congr_ae (ae_restrict_of_ae h1)]; simp
  exact (hcont.ae_eq_iff_eq μ continuous_const).1 h2
end GlobalTheory.CuspRep
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], ∀ F ∈ GlobalTheory.Cusp.L2cusp V μ, ∀ ψ : GA D V → ℂ, Continuous ψ → LeftInv (GQ V) ψ → lift (GQ V) F =ᵐ[μ] ψ → IsCuspFun V ψ := by
  first | exact @GlobalTheory.CuspRep.isCuspFun_of_mem_L2cusp | exact GlobalTheory.CuspRep.isCuspFun_of_mem_L2cusp | (intros; apply GlobalTheory.CuspRep.isCuspFun_of_mem_L2cusp <;> assumption)
