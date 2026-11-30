-- Prove2me | solution 1 for GlobalTheory.EigenGenerator.norm_padicEmbedding_le_one_of_mem_inverseHalfDifferent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:04:55.580197+00:00
-- url     : https://prove2.me/submissions/5997a15a-e5b4-40c3-a793-b3f33c2388d3

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_aa.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ShapeDegreeParity
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_TeichmullerFactorisation
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Theorems.hex_14.hex_2c.Thm_P2M_GlobalTheory_EigenGenerator_natCast_mem_primeOf__7d38c151fe5e
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_47.hex_40.Thm_UpperTheory_Ram_QSq_notMem
import Theorems.hex_22.hex_1b.Thm_UpperTheory_Ram_half_not_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.InertCompare Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.EigenGenerator
variable (D : D7) {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.EigenGenerator
theorem _root_.solution (h2 : l ∉ D.host.small) (hq : l ≠ D.host.q) (ρ : D.host.E →+* ℂ_[l]) {a : D.host.E}
    (ha : a ∈ D.host.AA0) : ‖ρ a‖ ≤ 1 := by
  have hnot : ¬ D.host.𝔟 ≤ primeOf ρ :=
    UpperTheory.Ram.half_not_le D.host _ (UpperTheory.Ram.QSq_notMem D.host (Ideal.IsPrime.ne_top inferInstance) hl.out h2 hq
      (natCast_mem_primeOf' ρ))
  obtain ⟨z, hz, hzP⟩ := Set.not_subset.1 hnot
  have hB : ((D.host.𝔟 : Ideal (𝓞 D.host.E)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 (Formalism.L2.Pj.b_ne_bot D)
  unfold Host.AA0 at ha
  rw [FractionalIdeal.mem_inv_iff hB] at ha
  obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff _).1 (ha _ ((FractionalIdeal.mem_coeIdeal _).2 ⟨z, hz, rfl⟩))
  have h1 : 1 ≤ ‖ρ (z : D.host.E)‖ := not_lt.1 hzP
  have h3 : ‖ρ a‖ * ‖ρ (z : D.host.E)‖ ≤ 1 := by
    rw [← norm_mul, ← map_mul]
    have := norm_map_le_one ρ w
    rwa [RingOfIntegers.coe_eq_algebraMap, hw] at this
  exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans h3
end GlobalTheory.EigenGenerator
