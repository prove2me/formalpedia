-- Prove2me | solution 1 for GlobalTheory.SemiUnfold.map_semiMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:16:20.086398+00:00
-- url     : https://prove2.me/submissions/f6ac0dd2-357d-48a6-9368-c416f61acc57

import Mathlib
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Theorems.hex_66.hex_5d.Thm_GlobalTheory_SemiUnfold_countable_subgroupOf
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_81.hex_26.Thm_GlobalTheory_SemiMean_eq_of_rightInvariant
import Theorems.hex_0b.hex_5d.Thm_GlobalTheory_SemiMean_isMulRightInvariant_semi
import Theorems.hex_89.hex_de.Thm_GlobalTheory_Unf_SemiFd_isFundamentalDomain_semi
import Theorems.hex_09.hex_40.Thm_GlobalTheory_Unf_SemiFd_semiMap_injective
import Theorems.hex_7f.hex_ef.Thm_GlobalTheory_Unf_SemiFd_semiMap_me
import Theorems.hex_5f.hex_0d.Thm_GlobalTheory_Unf_SemiFd_semiMeas_eq
import Theorems.hex_31.hex_91.Thm_GlobalTheory_UnitU_isMulRightInvariant_of_fundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd GlobalTheory.SemiMean
open scoped Pointwise ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiUnfold
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.SemiUnfold
theorem _root_.solution (Γ N : Subgroup G) [DiscreteTopology Γ] [Countable Γ] (hN : IsClosed (N : Set G)) (s : K →* G)
    (hs : Continuous s) (hc : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N)
    (hinj : ∀ n ∈ N, ∀ n' ∈ N, ∀ h h', n * s h = n' * s h' → n = n' ∧ h = h')
    (ΓK : Subgroup K) [Countable ΓK] (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ ΓK)
    (hP : IsClosed ((N ⊔ s.range : Subgroup G) : Set G))
    (μ : Measure K) [μ.IsHaarMeasure] (𝓕 : Set K) (h𝓕 : IsFundamentalDomain ΓK 𝓕 μ) (h1 : μ 𝓕 = 1)
    (ν : Measure N) [ν.IsHaarMeasure] (𝓝 : Set N) (h𝓝 : IsFundamentalDomain (Γ.subgroupOf N) 𝓝 ν) (k1 : ν 𝓝 = 1)
    (μ' : Measure (N ⊔ s.range : Subgroup G)) (𝓕' : Set (N ⊔ s.range : Subgroup G)) (hμ' : μ'.IsHaarMeasure)
    (h𝓕' : IsFundamentalDomain (Γ.subgroupOf (N ⊔ s.range)) 𝓕' μ') (h1' : μ' 𝓕' = 1) :
    (μ.prod ν).map (semiMap N s) = μ' := by
  haveI : LocallyCompactSpace N := hN.locallyCompactSpace
  haveI : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : LocallyCompactSpace (N ⊔ s.range : Subgroup G) := hP.locallyCompactSpace
  haveI : SecondCountableTopology (N ⊔ s.range : Subgroup G) := TopologicalSpace.Subtype.secondCountableTopology _
  haveI := countable_subgroupOf Γ N
  haveI := countable_subgroupOf Γ (N ⊔ s.range)
  have hme := semiMap_me N s hN hs hinj
  have hi := semiMap_injective N s hinj
  haveI : μ.IsMulRightInvariant := GlobalTheory.UnitU.isMulRightInvariant_of_fundamentalDomain ΓK μ h𝓕
    (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top)
  haveI : ν.IsMulRightInvariant := GlobalTheory.UnitU.isMulRightInvariant_of_fundamentalDomain _ ν h𝓝
    (by rw [k1]; exact one_ne_zero) (by rw [k1]; exact ENNReal.one_ne_top)
  have hfd := isFundamentalDomain_semi N s hN hs hc hinj Γ ΓK hrat μ ν 𝓕 𝓝 h𝓕 h𝓝
  rw [semiMeas_eq, Subgroup.inf_subgroupOf_right] at hfd
  have hm1 : (μ.prod ν).map (semiMap N s) (semiMap N s '' (𝓕 ×ˢ 𝓝)) = 1 := by
    rw [hme.map_apply, Set.preimage_image_eq _ hi, Measure.prod_prod, h1, k1, one_mul]
  exact eq_of_rightInvariant _ μ' _ 𝓕' _ hμ' h𝓕' h1' hme.sigmaFinite_map
    (isMulRightInvariant_semi N s hN hs hc μ ν) hfd hm1
end GlobalTheory.SemiUnfold
