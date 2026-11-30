-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.infinityCoord_span_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:50.28753+00:00
-- url     : https://prove2.me/submissions/d1bc3601-8d96-4a5a-a501-56e759cc1f41

import Mathlib
import Definitions.hex_30.hex_f7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_SeamDefs
import Definitions.hex_c1.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_InfinityCoordAlgebraicIndependent
import Theorems.hex_a8.hex_1e.Thm_P2M_CrystallineSemistableComparison_Pb_tpow_add__9b4161b6b3bf
import Theorems.hex_d8.hex_49.Thm_CrystallineSemistableComparison_Pb_tpow_single
import Theorems.hex_89.hex_8e.Thm_CrystallineSemistableComparison_Pb_torusS_le_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution (t : Fin (n + 1) → Rˣ) :
    ∀ a ∈ torusS K t (Finset.univ.erase 0), (((t 0)⁻¹ : Rˣ) : R) ^ (n + 2) * a ∈
      Submodule.span K (tpow t '' {m | ∑ k, m k < -((n : ℤ) + 1)}) := by
  intro a ha
  have hc : (((t 0)⁻¹ : Rˣ) : R) ^ (n + 2) = tpow t (Pi.single 0 (-((n : ℤ) + 2))) := by
    rw [tpow_single, ← Units.val_pow_eq_pow_val]
    congr 1
  have key : Submodule.span K (tpow t '' expS (Finset.univ.erase (0 : Fin (n + 2)))) ≤
      (Submodule.span K (tpow t '' {m | ∑ k, m k < -((n : ℤ) + 1)})).comap
        (LinearMap.mulLeft K ((((t 0)⁻¹ : Rˣ) : R) ^ (n + 2))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    have hm' := (mem_exponentSet_zero_iff m).1 hm
    refine Submodule.subset_span ⟨m + Pi.single 0 (-((n : ℤ) + 2)), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib]
      simp
      linarith
    · rw [tpow_add', ← hc, LinearMap.mulLeft_apply, mul_comm]
  exact key (torusS_le_span t _ ha)
end CrystallineSemistableComparison.Pb
