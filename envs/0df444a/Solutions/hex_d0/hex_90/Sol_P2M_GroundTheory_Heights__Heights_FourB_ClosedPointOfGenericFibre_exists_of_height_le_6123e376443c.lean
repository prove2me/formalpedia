-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_exists_of_height_le_6123e376443c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:17.632644+00:00
-- url     : https://prove2.me/submissions/50864d0c-07e8-4ab6-8231-7fd71958f6bc

import Mathlib
import Definitions.hex_da.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsClosedPointGenericFibre
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Definitions.hex_11.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PClosedPointOfGenericFibre
import Theorems.hex_db.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_finiteRingKrullDim_of_finiteType_int_2b1cdbf1fcac
import Theorems.hex_ae.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_finiteType_int_979adcde31c2
import Theorems.hex_2e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_isMaximal_comap_of_isMaximal_b84c1c04496c
import Theorems.hex_1f.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_comap_ne_bot_of_isMaximal_2db500e960e1
import Theorems.hex_f6.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_two_le_height_of_not_isAlgebraic_9373e460ec68
import Theorems.hex_0b.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FourB_ClosedPointOfGenericFibre_exists_isPrime_ne_bot_le_notMem_c42286b5a52f
import Theorems.hex_31.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_comap_map_mk
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_add_height_map_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open IsDedekindDomain NumberField
open GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
namespace GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
theorem _root_.solution (F : Type) [Field F] [NumberField F] (n : ℕ) :
    ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra (𝓞 F) R] [Algebra.FiniteType (𝓞 F) R],
      Function.Injective (algebraMap (𝓞 F) R) → ∀ (M : Ideal R) (g : R), M.IsMaximal → g ≠ 0 →
      M.height ≤ n → ∃ Q : Ideal R, Q.IsPrime ∧ Q ≤ M ∧ Q.comap (algebraMap (𝓞 F) R) = ⊥ ∧
        g ∉ Q ∧ Algebra.IsAlgebraic (𝓞 F) (R ⧸ Q) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro R _ _ _ _ hinj M g hM hg hn
  by_cases halg : Algebra.IsAlgebraic (𝓞 F) R
  · refine ⟨⊥, Ideal.isPrime_bot, bot_le, ?_, by simpa using hg, ?_⟩
    · ext c
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot, map_eq_zero_iff _ hinj]
    · exact ⟨fun x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective (𝓞 F) (⊥ : Ideal R) x
        exact (halg.isAlgebraic r).algHom _⟩
  have h2 := two_le_height_of_not_isAlgebraic F R hinj halg M hM
  have hp := isMaximal_comap_of_isMaximal F R M hM
  obtain ⟨h, hhp, hh0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (comap_ne_bot_of_isMaximal F R M hM)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing (𝓞 F) R
  obtain ⟨P, hPp, hP0, hPM, htP⟩ := exists_isPrime_ne_bot_le_notMem M h2
    (algebraMap (𝓞 F) R h * g) (mul_ne_zero ((map_ne_zero_iff _ hinj).mpr hh0) hg)
  have hgP : g ∉ P := fun hgP => htP (P.mul_mem_left _ hgP)
  have hPO : P.comap (algebraMap (𝓞 F) R) = ⊥ := by
    by_contra hne
    have hmax := Ideal.IsPrime.isMaximal (Ideal.comap_isPrime (algebraMap (𝓞 F) R) P) hne
    have heq : P.comap (algebraMap (𝓞 F) R) = M.comap (algebraMap (𝓞 F) R) :=
      hmax.eq_of_le hp.ne_top (Ideal.comap_mono hPM)
    have hhP : h ∈ P.comap (algebraMap (𝓞 F) R) := heq ▸ hhp
    exact htP (P.mul_mem_right _ hhP)
  have : Algebra.FiniteType (𝓞 F) (R ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (𝓞 F) P) (Ideal.Quotient.mkₐ_surjective _ P)
  have hinj' : Function.Injective (algebraMap (𝓞 F) (R ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem] at hc
    have hc' : c ∈ P.comap (algebraMap (𝓞 F) R) := hc
    rwa [hPO, Ideal.mem_bot] at hc'
  set M' := M.map (Ideal.Quotient.mk P) with hM'def
  have hM' : M'.IsMaximal :=
    hM.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPM)
  have hg' : Ideal.Quotient.mk P g ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]

  have := finiteType_int F R
  have := finiteRingKrullDim_of_finiteType_int R
  have hsum := ReciprocityTheory.ChartRestriction.G.Geo.DimF.height_add_height_map_le (q := P) (M := M) hPM
  have hP1 : 1 ≤ P.height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hP0
  have hht : M'.height + 1 ≤ (n : ℕ∞) := by
    calc M'.height + 1 ≤ P.height + M'.height := by rw [add_comm]; gcongr
      _ ≤ M.height := hsum
      _ ≤ n := hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
    rcases n with _ | k
    · exact absurd hht (by simp)
    · exact ⟨k, rfl⟩
  have hk : M'.height ≤ k := by
    rw [Nat.cast_add, Nat.cast_one] at hht
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp hht
  obtain ⟨Q', hQ'p, hQ'M, hQ'O, hgQ', hQ'alg⟩ :=
    ih k (Nat.lt_succ_self k) (R ⧸ P) hinj' M' (Ideal.Quotient.mk P g) hM' hg' hk

  set Q := Q'.comap (Ideal.Quotient.mk P) with hQdef
  refine ⟨Q, Ideal.comap_isPrime _ _, ?_, ?_, hgQ', ?_⟩
  · exact (Ideal.comap_mono hQ'M).trans (ReciprocityTheory.ChartRestriction.G.Geo.DimF.comap_map_mk hPM).le
  · ext c
    rw [Ideal.mem_comap, Ideal.mem_bot, hQdef, Ideal.mem_comap, Ideal.Quotient.mk_algebraMap,
      ← Ideal.mem_comap, hQ'O, Ideal.mem_bot]
  · refine Algebra.IsAlgebraic.of_injective (Ideal.quotientMapₐ Q' (Ideal.Quotient.mkₐ (𝓞 F) P) le_rfl) ?_
    exact Ideal.quotientMap_injective
end GroundTheory.Heights₂.Heights.FourB.ClosedPointOfGenericFibre
