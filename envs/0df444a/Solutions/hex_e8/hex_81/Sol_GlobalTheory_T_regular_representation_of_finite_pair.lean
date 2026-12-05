-- Prove2me | solution 1 for GlobalTheory.T.regular_representation_of_finite_pair
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:38:33.126586+00:00
-- url     : https://prove2.me/submissions/3d3d2a89-ccf2-4a20-a5c7-5e9bd7e986dd

import Mathlib
import Definitions.hex_78.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularRepresentationOfFinitePair
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_3b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularRepresentationOfFinitePairStatement
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_66.hex_d6.Thm_GlobalTheory_QuotRegular_continuous_reg
import Theorems.hex_30.hex_6f.Thm_GlobalTheory_QuotRegular_norm_reg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
variable {Γ} {μ : Measure G} [μ.IsMulLeftInvariant] [Countable Γ] {𝓕 : Set G}
theorem ae_of_ae_quot (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {p : Quotient (QuotientGroup.rightRel Γ) → Prop}
    (hp : ∀ᵐ q ∂((μ.restrict 𝓕).map (cl Γ)), p q) : ∀ᵐ x ∂μ, p (cl Γ x) := by
  have h1 := ae_of_ae_map (measurable_cl Γ).aemeasurable hp
  rw [ae_restrict_iff'₀ h𝓕.nullMeasurableSet] at h1
  have h2 : ∀ᵐ y ∂μ, ∀ γ : Γ, (γ : G) * y ∈ 𝓕 → p (cl Γ ((γ : G) * y)) :=
    ae_all_iff.2 fun γ => (measurePreserving_mul_left μ (γ : G)).quasiMeasurePreserving.ae h1
  filter_upwards [h2, h𝓕.ae_covers] with y hy hc
  obtain ⟨γ, hγ⟩ := hc
  simpa only [cl_mul] using hy γ hγ
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
variable {Γ} {μ : Measure G} [μ.IsMulLeftInvariant] [Countable Γ] {𝓕 : Set G}
variable [μ.IsMulRightInvariant]
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
section General
variable {G : Type} [Group G] (Γ : Subgroup G)
variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
variable {Γ} {μ : Measure G} [μ.IsMulLeftInvariant] [Countable Γ] {𝓕 : Set G}
variable [μ.IsMulRightInvariant]
theorem reg_val (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (g : G) (F : Lp ℂ 2 ((μ.restrict 𝓕).map (cl Γ))) :
    ∀ᵐ x ∂μ, reg h𝓕 g F (cl Γ x) = F (cl Γ (x * g)) :=
  ae_of_ae_quot h𝓕 (p := fun q => reg h𝓕 g F q = F (tr Γ g q))
    (Lp.coeFn_compMeasurePreserving F (measurePreserving_tr h𝓕 g))
end General
end GlobalTheory.QuotRegular
end
end
section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal symmDiff Topology Pointwise
namespace GlobalTheory.QuotRegular
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.HolDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem exists_isReg : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)),
    FinPair V μ 𝓕 → ∃ ρ, IsReg V μ 𝓕 ρ := by
  intro D V μ 𝓕 h
  obtain ⟨h1, h2, -, h4, h5, -, h7⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  have := h.haar
  have := h.right
  exact ⟨reg h.fd, reg_val h.fd, norm_reg h.fd, continuous_reg h.fd⟩
end GlobalTheory.QuotRegular
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), FinPair V μ 𝓕 → ∃ ρ, IsReg V μ 𝓕 ρ := by
  first | exact @GlobalTheory.QuotRegular.exists_isReg | exact GlobalTheory.QuotRegular.exists_isReg | (intros; apply GlobalTheory.QuotRegular.exists_isReg <;> assumption)
