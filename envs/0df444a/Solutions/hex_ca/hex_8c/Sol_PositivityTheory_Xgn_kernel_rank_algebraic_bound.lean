-- Prove2me | solution 1 for PositivityTheory.Xgn.kernel_rank_algebraic_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:48:35.239806+00:00
-- url     : https://prove2.me/submissions/a580b382-ee96-48ba-9f62-9ce58e0bda42

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
import Definitions.hex_c9.hex_d0.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankAlgebraicBound
import Theorems.hex_8f.hex_6f.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_glue
import Theorems.hex_5a.hex_a3.Thm_PositivityTheory_Xgn_KernelRankAlgebraic_locmax

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (k W : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [AddCommGroup W] [Module k W] [FiniteDimensional k W] (r : ℕ) (ρ : 𝓞 E →+* Module.End k W), (∀ a : 𝓞 E, (ρ a).charpoly = ((Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom k)) ^ r) → (∀ a : 𝓞 E, a ≠ 0 → Module.finrank k (LinearMap.ker (ρ a)) ≤ r * padicValNat p (Algebra.norm ℤ a).natAbs) → ∃ x : Fin r → W, LinearIndependent k (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ρ (RingOfIntegers.basis E q.2) (x q.1)) ∧ Submodule.span k (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) => ρ (RingOfIntegers.basis E q.2) (x q.1)) = ⊤ := by
  intro E _ _ k W _ _ p _ _ _ _ _ r ρ hch hker
  classical
  let φ : k ⊗[ℤ] 𝓞 E →ₐ[k] Module.End k W :=
    Algebra.TensorProduct.lift (Algebra.ofId k (Module.End k W)) ρ.toIntAlgHom
      (fun c _ => Algebra.commutes c _)
  have hφ : ∀ (c : k) (a : 𝓞 E), φ (c ⊗ₜ[ℤ] a) = c • ρ a := fun c a => by
    rw [Algebra.smul_def]; rfl
  letI : Module (k ⊗[ℤ] 𝓞 E) W := Module.compHom W φ.toRingHom
  have hs : ∀ (a : k ⊗[ℤ] 𝓞 E) (w : W), a • w = φ a w := fun _ _ => rfl
  haveI : IsScalarTower k (k ⊗[ℤ] 𝓞 E) W := ⟨fun c a w => by
    rw [hs, hs, map_smul]; rfl⟩
  haveI : Module.Finite (k ⊗[ℤ] 𝓞 E) W := Module.Finite.of_restrictScalars_finite k _ _
  haveI : IsArtinianRing (k ⊗[ℤ] 𝓞 E) := IsArtinianRing.of_finite k _
  have h1 : ∀ a : 𝓞 E,
      (Algebra.lsmul k k W ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) : Module.End k W) = ρ a := by
    intro a
    ext w
    rw [Algebra.lsmul_coe]
    show ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) • w = _
    rw [hs, hφ, one_smul]
  have h2 : ∀ a : 𝓞 E, (Algebra.lsmul k k (k ⊗[ℤ] 𝓞 E) ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) :
        Module.End k (k ⊗[ℤ] 𝓞 E)).charpoly =
      (Algebra.lmul ℤ (𝓞 E) a : Module.End ℤ (𝓞 E)).charpoly.map (Int.castRingHom k) := by
    intro a
    have e : (Algebra.lsmul k k (k ⊗[ℤ] 𝓞 E) ((1 : k) ⊗ₜ[ℤ] a : k ⊗[ℤ] 𝓞 E) :
        Module.End k (k ⊗[ℤ] 𝓞 E)) = (Algebra.lmul ℤ (𝓞 E) a).baseChange k := by
      rw [Algebra.baseChange_lmul]
      exact LinearMap.ext fun _ => rfl
    rw [e, LinearMap.charpoly_baseChange, algebraMap_int_eq]
  obtain ⟨x, hx⟩ := PositivityTheory.Xgn.KernelRankAlgebraic.glue (A := k ⊗[ℤ] 𝓞 E) (W := W) r
    (PositivityTheory.Xgn.KernelRankAlgebraic.locmax p r (fun a => by rw [h1, h2, hch])
      (fun a ha => by rw [h1]; exact hker a ha))
  have hspan : Submodule.span k (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      ρ (RingOfIntegers.basis E q.2) (x q.1)) = ⊤ := by
    set S := Submodule.span k (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      ρ (RingOfIntegers.basis E q.2) (x q.1)) with hS
    have hR : ∀ (a : 𝓞 E) (i : Fin r), ρ a (x i) ∈ S := by
      intro a i
      rw [← (RingOfIntegers.basis E).sum_repr a, map_sum, LinearMap.sum_apply]
      refine S.sum_mem fun q _ => ?_
      rw [map_zsmul, LinearMap.smul_apply]
      exact S.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨(i, q), rfl⟩) _
    have hA : ∀ (a : k ⊗[ℤ] 𝓞 E) (i : Fin r), a • x i ∈ S := by
      intro a i
      induction a using TensorProduct.induction_on with
      | zero => rw [zero_smul]; exact S.zero_mem
      | tmul c a => rw [hs, hφ, LinearMap.smul_apply]; exact S.smul_mem _ (hR a i)
      | add a b ha hb => rw [add_smul]; exact S.add_mem ha hb
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Submodule.span (k ⊗[ℤ] 𝓞 E) (Set.range x) := by rw [hx]; trivial
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw
    exact S.sum_mem fun i _ => hA _ i
  refine ⟨x, linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_, hspan⟩
  have hd := congrArg Polynomial.natDegree (hch 0)
  rw [LinearMap.charpoly_natDegree, Polynomial.natDegree_pow,
    (LinearMap.charpoly_monic _).natDegree_map, LinearMap.charpoly_natDegree,
    Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 E)] at hd
  rw [hd, Fintype.card_prod, Fintype.card_fin]
end PositivityTheory.Xgn
