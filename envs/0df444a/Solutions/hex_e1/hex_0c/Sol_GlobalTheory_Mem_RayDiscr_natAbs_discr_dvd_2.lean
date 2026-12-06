-- Prove2me | solution 2 for GlobalTheory.Mem.RayDiscr.natAbs_discr_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:44:45.778944+00:00
-- url     : https://prove2.me/submissions/22fe0b78-4d19-4cee-935d-1e10caaa856f

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassFieldFinrankPowPrincipal
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_59.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemDifferentIdeal
import Theorems.hex_b1.hex_65.Thm_GlobalTheory_Mem_RayDiscr_natCast_mem_differentIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RayDiscr
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GlobalTheory.Mem.RayDiscr
theorem _root_.solution : RayField → ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (M : ℕ), Squarefree M → Nat.Coprime M (discr K).natAbs → IsRayField K L (natIdeal K M) →
      (discr L).natAbs ∣ (discr K).natAbs ^ Module.finrank K L * M ^ Module.finrank ℚ L := by
  intro hR K L _ _ _ _ _ M hM hc h
  have h1 := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.2 (natCast_mem_differentIdeal hR hM hc h))
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at h1
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L), mul_comm]
  exact mul_dvd_mul_left _ h1
end GlobalTheory.Mem.RayDiscr
