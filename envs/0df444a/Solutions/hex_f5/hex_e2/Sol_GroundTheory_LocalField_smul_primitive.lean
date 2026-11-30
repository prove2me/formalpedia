-- Prove2me | solution 1 for GroundTheory.LocalField.smul_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:24:20.066938+00:00
-- url     : https://prove2.me/submissions/6e0f50fb-62cb-45bb-bc82-8e7742027de6

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Theorems.hex_5f.hex_c3.Thm_GroundTheory_LocalField_FormalGroup_mem_lubinTateTorsion
import Theorems.hex_cd.hex_9c.Thm_GroundTheory_LocalField_FormalGroup_primitive_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}
namespace GroundTheory.LocalField
theorem _root_.solution (hf : IsLubinTateSeries π f) {n k : ℕ} (hk : k < n)
    {l : IdealPoint Ω (lubinTateFormalGroup hπ hf)} (hl : l ∈ lubinTateTorsion Ω hf n)
    (hl' : l ∉ lubinTateTorsion Ω hf (n - 1)) {w : 𝒪[K]} (hw : ¬ π ∣ w) :
    (π ^ k * w) • l ∈ lubinTateTorsion Ω hf (n - k) ∧
      (π ^ k * w) • l ∉ lubinTateTorsion Ω hf (n - k - 1) := by
  have hspec := (primitive_spec hπ hf hl hl').1
  rw [mem_lubinTateTorsion] at hl
  refine ⟨?_, ?_⟩
  · rw [mem_lubinTateTorsion, smul_smul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le,
      mul_comm, mul_smul, hl, smul_zero]
  · rw [mem_lubinTateTorsion, smul_smul, ← mul_assoc, ← pow_add,
      show n - k - 1 + k = n - 1 by omega, hspec, Ideal.mem_span_singleton]
    intro h
    apply hw
    have e : π ^ n = π ^ (n - 1) * π := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [e] at h
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)).1 h
end GroundTheory.LocalField
