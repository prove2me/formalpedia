-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_pow_smul_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:59:39.734335+00:00
-- url     : https://prove2.me/submissions/bfe4d27a-9084-40c2-8355-b4d409873267

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
variable (F : X.Modules) [F.IsQuasicoherent]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) {ι : Type*}
    [Fintype ι] (m : ι → Γ(F, U))
    (hm : Submodule.span Γ(X, X.basicOpen f) (Set.range fun i => resF F (X.basicOpen_le f) (m i)) = ⊤)
    (x : Γ(F, U)) : ∃ n : ℕ, f ^ n • x ∈ Submodule.span Γ(X, U) (Set.range m) := by
  have := hU.isLocalization_basicOpen f
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp
    (hm ▸ Submodule.mem_top : resF F (X.basicOpen_le f) x ∈ _)
  choose p hab using fun i => IsLocalization.surj (Submonoid.powers f) (c i)
  let a : ι → Γ(X, U) := fun i => (p i).1
  choose k hk using fun i => (Submonoid.mem_powers_iff _ _).mp (p i).2.2
  let B := ∑ i, k i
  have hkB : ∀ i, k i ≤ B := fun i => Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  let n : Γ(F, U) := ∑ i, (a i * f ^ (B - k i)) • m i
  have hn : n ∈ Submodule.span Γ(X, U) (Set.range m) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hres : resF F (X.basicOpen_le f) (f ^ B • x - n) = 0 := by
    rw [map_sub, resF_smul, ← hc, Finset.smul_sum, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [resF_smul, smul_smul, map_mul]
    congr 1
    have h1 := hab i
    rw [← hk i] at h1
    change c i * resO (X.basicOpen_le f) (f ^ k i) = resO (X.basicOpen_le f) (a i) at h1
    rw [← h1, mul_comm, mul_assoc, ← map_mul, ← pow_add, Nat.add_sub_cancel' (hkB i)]
  obtain ⟨E, hE⟩ := qcoh_exists_pow_smul_eq_zero F hU f _ hres
  refine ⟨E + B, ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at hE
  rw [hE]
  exact Submodule.smul_mem _ _ hn
end GroundTheory.Arith.SchemeCoh
