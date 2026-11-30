-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_levB_EV_bdfbed22a683
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:10:47.567137+00:00
-- url     : https://prove2.me/submissions/a95e0b5d-4aed-4c4f-9f7c-ef30f8a59593

import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Theorems.hex_80.hex_0d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_levB_actX_b87bf943bb5f
import Theorems.hex_c0.hex_19.Thm_P2M_Formalism_BasicNotions_Examples__NZ_levB_chi_5df686595823

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (γ : ↥(Γsub P hp)) : ∃ z : ℤ, ((levB P hp).χ γ : O) • (levB P hp).actX γ (EV P) = (p : Kf) ^ z • EV P := by
  obtain ⟨z, hz⟩ := γ.2
  refine ⟨z, ?_⟩
  rw [levB_actX, hz, levB_chi, ← algebraMap_smul Kf, smul_smul]
  congr 1
  rw [mul_comm, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
end Formalism.BasicNotions.Examples₂.NZ
