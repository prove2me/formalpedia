-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.idx_bound_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:52:15.798926+00:00
-- url     : https://prove2.me/submissions/03b6c0a0-53d2-4b32-bca1-be4b53d19957

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
import Theorems.hex_5c.hex_d8.Thm_Formalism_MainNotions_Gaps_T0_phiC_nonneg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_b6.Thm_Formalism_LatticeBaseChangeAlt_isLattice_span_image_alt
import Theorems.hex_87.hex_f7.Thm_Formalism_LatticeBaseChangeAlt_localStepClosed
import Theorems.hex_61.hex_ee.Thm_Formalism_LatticeBaseChangeAlt_localStepDescent
import Theorems.hex_8a.hex_32.Thm_Formalism_MainNotions_Gaps_T0_finDim_of_isLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.T0
theorem _root_.solution (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (e : ℕ) (nu c : ℝ) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (hTe : (T : ℝ) * nu ≤ (e : ℝ)) (L : LocDat X ka la) (hLat : InLat X ka la S wL wF T)
    (hExt : L.InExt) (hν : ∀ z, L.ν z ≤ nu + c * L.v z)
    (hint : ∀ z, ∃ m : ℤ, (L.ep z : ℝ) * L.ν z = m) (hep : ∀ z, 1 ≤ L.ep z)
    (hRes : L.InRes S wL wF T e) (hPts : L.InPts T e) (hLead : L.InLead)
    (U : Submodule (X.Kl la) ↥(WL X ka la)) :
    (Formalism.LatticeIndexTer.idx (X.Ol la) ↥(WL X ka la) (MW X ka la ⊓ U.restrictScalars (X.Ol la))
              (ThW X S ka wL wF T la ⊓ U.restrictScalars (X.Ol la)) : ℝ) ≤
      (e : ℝ) * (finrank (X.Kl la) U : ℝ) + L.err T c := by
  obtain ⟨hMlat, hΘlat⟩ := hLat
  obtain ⟨hbc, hϖ, hϖ'⟩ := hExt
  have : FiniteDimensional (X.Kl la) ↥(WL X ka la) := finDim_of_isLat _ hMlat
  have hM₁ := Formalism.LatticeBaseChangeAlt.isLattice_span_image_alt (X.Ol la) L.O' (X.Kl la) L.K' ↥(WL X ka la) L.V₁ L.bc hbc _ hMlat
  have hΘ₁ := Formalism.LatticeBaseChangeAlt.isLattice_span_image_alt (X.Ol la) L.O' (X.Kl la) L.K' ↥(WL X ka la) L.V₁ L.bc hbc _ hΘlat
  have : FiniteDimensional L.K' L.V₁ := finDim_of_isLat _ hM₁
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := hRes
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hPts
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hLead
  have key := Formalism.LatticeBaseChangeAlt.localStepClosed L.ι L.ep L.f L.ν L.v nu c T L.R L.I
    hep hT hc (fun z => phiC_nonneg X la (L.y z)) hν L.O' L.K' L.K₁ L.V₁ L.Wsec
    (algebraMap (X.Ol la) L.O' L.ϖ) hϖ' (L.up (MW X ka la)) (L.up (ThW X S ka wL wF T la)) L.N₁ L.Z L.Zm L.N'
    e L.be L.n L.th L.c L.AA L.AA' L.N₁' L.ρ L.a L.a' hM₁ hΘ₁
    r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19
    (Or.inl ⟨hTe, hint⟩) L.Rr L.Aq L.xq L.nq L.Fq L.rq p1 p2 p3 p4 p5 p6 p7 p8
    L.A0 L.n1 L.F1 L.ι1 L.deg L.δ L.t L.σ L.u l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    (Submodule.span L.K' (L.bc '' (U : Set ↥(WL X ka la))))
  have hd : (0 : ℝ) < (finrank L.K' L.K₁ : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank L.K' L.K₁)
  have desc := Formalism.LatticeBaseChangeAlt.localStepDescent (X.Ol la) L.O' (X.Kl la) L.K' ↥(WL X ka la) L.V₁ L.bc hbc L.ϖ hϖ hϖ'
    (MW X ka la) (ThW X S ka wL wF T la) U hMlat hΘlat (finrank L.K' L.K₁ : ℝ)
    ((L.R : ℝ) * ((T : ℝ) * c * ∑ z, ((L.ep z : ℝ) * L.f z) * L.v z) +
      (L.R : ℝ) * (L.I : ℝ) + ((Module.length L.O' (↥L.Zm ⧸ L.Z.comap L.Zm.subtype)).toNat : ℝ))
    (((IsDiscreteValuationRing.addVal L.O' L.a).toNat : ℝ) -
        ((IsDiscreteValuationRing.addVal L.O' L.a').toNat : ℝ) +
        (finrank L.K' L.K₁ : ℝ) * (L.n : ℝ) * (L.be : ℝ)) e
    (by
      refine le_trans key (le_of_eq ?_)
      ring)
  unfold LocDat.err
  rw [← mul_le_mul_iff_right₀ hd]
  refine le_trans desc (le_of_eq ?_)
  field_simp
  ring
end Formalism.MainNotions.Gaps.T0
