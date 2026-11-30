-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.KT.inner_map_iotaC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:41:18.33421+00:00
-- url     : https://prove2.me/submissions/b975dc1e-a9f7-40e0-92f6-d7d6f37d8711

import Mathlib
import Definitions.hex_a0.hex_ac.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_IsClosedDivisorComponent
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Theorems.hex_27.hex_39.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_iotaC_mul
import Theorems.hex_21.hex_7a.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_iotaC_kC
import Theorems.hex_8f.hex_af.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_iotaC_dC
import Theorems.hex_fd.hex_dc.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_exists_kakC
import Theorems.hex_43.hex_1a.Thm_GroundTheory_Automorphic_ArchWhittakerC_KT_inner_map_kak
import Theorems.hex_b8.hex_d5.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_smul_one_of_commute
import Theorems.hex_10.hex_e4.Thm_GroundTheory_Automorphic_ArchWhittaker_eq_zero_of_forall_inner_map
import Theorems.hex_a7.hex_fa.Thm_GroundTheory_Automorphic_ArchWhittaker_topologicalClosure_span_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open GroundTheory.Automorphic.ArchWhittakerC.KT
open Matrix MeasureTheory Complex Finset
open GroundTheory.Automorphic.ArchWhittaker (topologicalClosure_span_orbit eq_zero_of_forall_inner_map
  eq_smul_one_of_commute)
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)
namespace GroundTheory.Automorphic.ArchWhittakerC.KT
theorem _root_.solution {n : ℕ} {q : ℤ} {x y : H} (hx : x ∈ W σ n q) (hy : y ∈ W σ n q) (g : GL2C) :
    ⟪y, σ (iotaC g) x⟫_ℂ = ⟪y, σ g x⟫_ℂ := by
  obtain ⟨k₁, k₂, d₁, d₂, h₁, h₂, rfl⟩ := exists_kakC g
  rw [iotaC_mul, iotaC_mul, iotaC_kC, iotaC_kC, iotaC_dC, ← mul_assoc, inner_map_kak σ hx hy,
    inner_map_kak σ hx hy, transposeU_transposeU]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
end GroundTheory.Automorphic.ArchWhittakerC.KT
