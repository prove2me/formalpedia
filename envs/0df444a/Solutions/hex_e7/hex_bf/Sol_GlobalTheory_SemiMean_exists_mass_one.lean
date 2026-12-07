-- Prove2me | solution 1 for GlobalTheory.SemiMean.exists_mass_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:56:49.307166+00:00
-- url     : https://prove2.me/submissions/04c3f7a9-ec4a-4141-8575-f6da475bae88

import Mathlib
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_0d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactLatticeUnitCovolume
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantSemi
import Theorems.hex_b8.hex_7c.Thm_GlobalTheory_SemiMean_isClosed_of_cocompact
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4f.hex_e1.Thm_GlobalTheory_HaarFundDom_exists_haar_fundDom_mass_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Unf.SemiFd
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SemiMean
variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [LocallyCompactSpace K]
  [SecondCountableTopology K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
namespace GlobalTheory.SemiMean
theorem _root_.solution (Γ N : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    (hc : ∃ C : Set N, IsCompact C ∧ ∀ n : N, ∃ γ ∈ Γ.subgroupOf N, γ * n ∈ C) :
    ∃ (ν : Measure N) (𝓝 : Set N), ν.IsHaarMeasure ∧ IsFundamentalDomain (Γ.subgroupOf N) 𝓝 ν ∧ ν 𝓝 = 1 := by
  haveI : LocallyCompactSpace N := (isClosed_of_cocompact Γ N hc).locallyCompactSpace
  haveI : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _
  let j : Γ.subgroupOf N → Γ := fun g => ⟨g.1.1, g.2⟩
  have hj : Function.Injective j := fun g h hgh => Subtype.ext (Subtype.ext (congrArg Subtype.val hgh :))
  haveI : Countable (Γ.subgroupOf N) := hj.countable
  haveI : DiscreteTopology (Γ.subgroupOf N) := DiscreteTopology.of_continuous_injective (f := j)
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _) hj
  obtain ⟨C, hC, hs⟩ := hc
  refine GlobalTheory.HaarFundDom.exists_haar_fundDom_mass_one N (Γ.subgroupOf N) C hC fun g => ?_
  obtain ⟨γ, hγ, hk⟩ := hs g
  exact ⟨⟨γ, hγ⟩, hk⟩
end GlobalTheory.SemiMean
