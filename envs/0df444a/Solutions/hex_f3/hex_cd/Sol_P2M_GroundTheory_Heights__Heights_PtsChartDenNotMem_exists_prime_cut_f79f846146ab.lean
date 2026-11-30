-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_prime_cut_f79f846146ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:07:51.357448+00:00
-- url     : https://prove2.me/submissions/c60ebc51-ed07-4123-aa27-f6ef7dc82528

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem
import Theorems.hex_01.hex_17.Thm_ReciprocityTheory_CA_exists_dim_trdeg_field
import Theorems.hex_13.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_KH_dimPIT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsChartDenNotMem
theorem _root_.solution {σ : Type} [Fintype σ] (M : Ideal (MvPolynomial σ ℂ)) [M.IsPrime] (d : ℕ) :
    ∀ (n : ℕ) (ℓ : Fin n → MvPolynomial σ ℂ) (V : Ideal (MvPolynomial σ ℂ)) (s : ℕ), V.IsPrime → V ≤ M →
      (∀ j, ℓ j ∈ M) → ringKrullDim (MvPolynomial σ ℂ ⧸ V) = (s : WithBot ℕ∞) → d + n ≤ s →
      ∃ W : Ideal (MvPolynomial σ ℂ), W.IsPrime ∧ V ≤ W ∧ (∀ j, ℓ j ∈ W) ∧
        ∃ t : ℕ, ringKrullDim (MvPolynomial σ ℂ ⧸ W) = (t : WithBot ℕ∞) ∧ d ≤ t := by
  intro n
  induction n with
  | zero =>
    intro ℓ V s hV _ _ hs hds
    exact ⟨V, hV, le_rfl, fun j => j.elim0, s, hs, by omega⟩
  | succ n ih =>
    intro ℓ V s hV hVM hℓ hs hds
    by_cases h0 : ℓ 0 ∈ V
    · obtain ⟨W, hW, hVW, hℓW, t, ht, hdt⟩ :=
        ih (fun j => ℓ j.succ) V s hV hVM (fun j => hℓ _) hs (by omega)
      refine ⟨W, hW, hVW, fun j => ?_, t, ht, hdt⟩
      induction j using Fin.cases with
      | zero => exact hVW h0
      | succ j => exact hℓW j
    · obtain ⟨W1, hW1, hW1M⟩ := Ideal.exists_minimalPrimes_le
        (sup_le hVM ((Ideal.span_singleton_le_iff_mem _).2 (hℓ 0)))
      have : W1.IsPrime := hW1.1.1
      have hpit := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.dimPIT ℂ σ V W1 (ℓ 0) hV h0 hW1
      have : IsDomain (MvPolynomial σ ℂ ⧸ W1) := Ideal.Quotient.isDomain W1
      have : Algebra.FiniteType ℂ (MvPolynomial σ ℂ ⧸ W1) :=
        Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ W1) (Ideal.Quotient.mkₐ_surjective ℂ W1)
      obtain ⟨s1, hs1, -⟩ := ReciprocityTheory.CA.exists_dim_trdeg_field (K := ℂ) (A := MvPolynomial σ ℂ ⧸ W1)
      rw [hs1, hs] at hpit
      have hs1s : s1 + 1 = s := by exact_mod_cast hpit
      obtain ⟨W, hW, hW1W, hℓW, t, ht, hdt⟩ :=
        ih (fun j => ℓ j.succ) W1 s1 hW1.1.1 hW1M (fun j => hℓ _) hs1 (by omega)
      have hVW1 : V ≤ W1 := le_sup_left.trans hW1.1.2
      have h0W1 : ℓ 0 ∈ W1 := hW1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      refine ⟨W, hW, hVW1.trans hW1W, fun j => ?_, t, ht, hdt⟩
      induction j using Fin.cases with
      | zero => exact hW1W h0W1
      | succ j => exact hℓW j
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem
