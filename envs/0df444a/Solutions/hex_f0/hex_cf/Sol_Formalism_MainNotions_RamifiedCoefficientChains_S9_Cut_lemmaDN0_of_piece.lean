-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut.lemmaDN0_of_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:05.680648+00:00
-- url     : https://prove2.me/submissions/0315e3da-425d-4e37-9350-9538edca63fb

import Mathlib
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_c2.hex_3d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkDcrisLSumZero
import Definitions.hex_06.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachQuotientCyclicDecomposition
import Theorems.hex_be.hex_ee.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_LD_uniformizer_mem_delta_invariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.LD
  Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n]
    (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
theorem _root_.solution (h0 : NinQbP W) : Formalism.MainNotions.N.Pv.LocalLengthBound.LemmaDN0 W := by
  intro d T₁ T₂ F b S η m hS hm i hi x hx
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.1 (h0 d T₁ T₂ F b S η m hS hm i hi x hx)
  rw [LinearMap.smul_apply, LinearMap.id_apply] at hxy
  have hπ := uniformizer_mem_delta_invariants W
  have hqp := qp_mem W hπ
  obtain ⟨X, hX⟩ : ∃ X : LetA O n, X = Formalism.MainNotions.LiftingTheory.qp W - W.π₀ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : LetA O n,
      c = ∑ k ∈ Finset.range S, X ^ k * Formalism.MainNotions.LiftingTheory.qp W ^ (S - 1 - k) := ⟨_, rfl⟩
  have hXeq : X = ((PD.p : ℕ) : LetA O n) := by
    rw [hX]
    unfold Formalism.MainNotions.LiftingTheory.qp
    ring
  have hgeom : c * (X - Formalism.MainNotions.LiftingTheory.qp W) = X ^ S - Formalism.MainNotions.LiftingTheory.qp W ^ S := by
    rw [hc]
    exact geom_sum₂_mul X (Formalism.MainNotions.LiftingTheory.qp W) S
  have hXmem : X ∈ W.AΔ := by
    rw [hX]
    exact Subalgebra.sub_mem _ hqp hπ
  have hcmem : c ∈ W.AΔ := by
    rw [hc]
    exact Subalgebra.sum_mem _ fun k _ =>
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hXmem _) (Subalgebra.pow_mem _ hqp _)
  have hXq : X - Formalism.MainNotions.LiftingTheory.qp W = -W.π₀ := by
    rw [hX]
    ring
  rw [hXq] at hgeom
  have hX' : X ^ S = W.π₀ * (-c) + Formalism.MainNotions.LiftingTheory.qp W ^ S := by
    linear_combination -hgeom
  have hscal : ((PD.p : O) ^ S) • x = (X ^ S) • x := by
    rw [hXeq, ← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hscal, hX', add_smul, mul_smul]
  refine Submodule.add_mem_sup ?_ ?_
  · exact Submodule.mem_map.2 ⟨(-c) • x, ndl_smul W T₂ i (Subalgebra.neg_mem _ hcmem) hx,
      by rw [LinearMap.smul_apply, LinearMap.id_apply]⟩
  · refine Submodule.mem_map.2 ⟨y, hy, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← hxy, ← mul_smul, ← pow_add, add_comm]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Cut
