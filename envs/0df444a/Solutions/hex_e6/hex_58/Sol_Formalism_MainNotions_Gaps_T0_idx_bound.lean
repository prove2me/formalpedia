-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.T0.idx_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:52:13.925964+00:00
-- url     : https://prove2.me/submissions/f778c4d8-3305-4a5a-b35c-bee482a583a8

import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SUnitsEulerDifference
import Definitions.hex_53.hex_d9.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosed
import Definitions.hex_7d.hex_54.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepDescent
import Definitions.hex_52.hex_d8.Def_Formalism_LogFactorialIndices_LogProductFormula
import Definitions.hex_a9.hex_ae.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QlenEqZeroOfLe
import Theorems.hex_8a.hex_32.Thm_Formalism_MainNotions_Gaps_T0_finDim_of_isLat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_b6.Thm_Formalism_LatticeBaseChangeAlt_isLattice_span_image_alt
import Theorems.hex_87.hex_f7.Thm_Formalism_LatticeBaseChangeAlt_localStepClosed
import Theorems.hex_61.hex_ee.Thm_Formalism_LatticeBaseChangeAlt_localStepDescent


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
theorem _root_.solution (large₂ : SizeData₂ D) (X : PJ D B P j) (H : KHyp) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ) (la : HeightOneSpectrum (𝓞 B.KO)) (e : ℕ)
    (hH1 : H1 large₂ X H S wL nus) (hT : 1 ≤ T) (hcc : 0 ≤ cc D large₂ H.Cc H.Ac H.CRc wL)
    (hTe : (T : ℝ) * nus la ≤ (e : ℝ)) (L : LocDat X ka la) (hOk : L.Ok S wL wF T e)
    (U : Submodule (X.Kl la) ↥(WL X ka la)) :
    (Formalism.LatticeIndexTer.idx (X.Ol la) ↥(WL X ka la) (MW X ka la ⊓ U.restrictScalars (X.Ol la))
              (ThW X S ka wL wF T la ⊓ U.restrictScalars (X.Ol la)) : ℝ) ≤
      (e : ℝ) * (finrank (X.Kl la) U : ℝ) + L.err T (cc D large₂ H.Cc H.Ac H.CRc wL) := by
  obtain ⟨⟨hMlat, hΘlat⟩, ⟨hbc, hϖ, hϖ'⟩, hTie, hRes, hPts, hLead⟩ := hOk
  have : FiniteDimensional (X.Kl la) ↥(WL X ka la) := finDim_of_isLat _ hMlat
  have hM₁ := Formalism.LatticeBaseChangeAlt.isLattice_span_image_alt (X.Ol la) L.O' (X.Kl la) L.K' ↥(WL X ka la) L.V₁ L.bc hbc _ hMlat
  have hΘ₁ := Formalism.LatticeBaseChangeAlt.isLattice_span_image_alt (X.Ol la) L.O' (X.Kl la) L.K' ↥(WL X ka la) L.V₁ L.bc hbc _ hΘlat
  have : FiniteDimensional L.K' L.V₁ := finDim_of_isLat _ hM₁
  have hν : ∀ z, L.ν z ≤ nus la + cc D large₂ H.Cc H.Ac H.CRc wL * L.v z := by
    intro z
    have h := hH1.2.2.2 la (L.y z)
    rw [(hTie z).1] at h
    exact EReal.coe_le_coe_iff.1 h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19⟩ := hRes
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hPts
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hLead
  have key := Formalism.LatticeBaseChangeAlt.localStepClosed L.ι L.ep L.f L.ν L.v (nus la) (cc D large₂ H.Cc H.Ac H.CRc wL) T L.R L.I
    (fun z => (hTie z).2.2.1) hT hcc (fun z => (hTie z).2.2.2) hν L.O' L.K' L.K₁ L.V₁ L.Wsec
    (algebraMap (X.Ol la) L.O' L.ϖ) hϖ' (L.up (MW X ka la)) (L.up (ThW X S ka wL wF T la)) L.N₁ L.Z L.Zm L.N'
    e L.be L.n L.th L.c L.AA L.AA' L.N₁' L.ρ L.a L.a' hM₁ hΘ₁
    r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19
    (Or.inl ⟨hTe, fun z => (hTie z).2.1⟩) L.Rr L.Aq L.xq L.nq L.Fq L.rq p1 p2 p3 p4 p5 p6 p7 p8
    L.A0 L.n1 L.F1 L.ι1 L.deg L.δ L.t L.σ L.u l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11
    (Submodule.span L.K' (L.bc '' (U : Set ↥(WL X ka la))))
  have hd : (0 : ℝ) < (finrank L.K' L.K₁ : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank L.K' L.K₁)
  have desc := Formalism.LatticeBaseChangeAlt.localStepDescent (X.Ol la) L.O' (X.Kl la) L.K' ↥(WL X ka la) L.V₁ L.bc hbc L.ϖ hϖ hϖ'
    (MW X ka la) (ThW X S ka wL wF T la) U hMlat hΘlat (finrank L.K' L.K₁ : ℝ)
    ((L.R : ℝ) * ((T : ℝ) * cc D large₂ H.Cc H.Ac H.CRc wL * ∑ z, ((L.ep z : ℝ) * L.f z) * L.v z) +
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
