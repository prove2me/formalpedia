-- Prove2me | solution 1 for GlobalTheory.ValZeroSection.glue_ratios
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:20:53.988391+00:00
-- url     : https://prove2.me/submissions/73de33d2-d949-48a2-8b10-cffa66d4f3c1

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection
namespace GlobalTheory.ValZeroSection
theorem _root_.solution {R C : Type} [CommRing R] (Ω : C → Type) [∀ Z, Field (Ω Z)] (e : ∀ Z, R →+* Ω Z)
    (M : ℕ → AddSubgroup R) (S : Finset C) (a : ∀ Z, Ω Z)
    (hmul : ∀ k f g, f ∈ M k → g ∈ M 1 → f * g ∈ M (k + 1))
    (hu : ∀ Z ∈ S, ∃ u ∈ M 1, e Z u ≠ 0)
    (hsplit : ∀ Z k, ∀ g ∈ M k, ∃ g' ∈ M k, e Z g' = e Z g ∧ ∀ Z', Z' ≠ Z → e Z' g' = 0)
    (hbir : ∀ Z ∈ S, ∃ k, ∃ p ∈ M k, ∃ q ∈ M k, e Z q ≠ 0 ∧ e Z p = a Z * e Z q) :
    ∃ k, ∃ p ∈ M (k + 1), ∃ q ∈ M (k + 1), ∀ Z ∈ S, e Z q ≠ 0 ∧ e Z p = a Z * e Z q := by
  classical
  have hup : ∀ Z ∈ S, ∀ k m, (∃ p ∈ M k, ∃ q ∈ M k, e Z q ≠ 0 ∧ e Z p = a Z * e Z q) →
      ∃ p ∈ M (k + m), ∃ q ∈ M (k + m), e Z q ≠ 0 ∧ e Z p = a Z * e Z q := by
    intro Z hZ k m hk
    obtain ⟨u, hu1, hu2⟩ := hu Z hZ
    induction m with
    | zero => exact hk
    | succ m ih =>
      obtain ⟨p, hp, q, hq, h1, h2⟩ := ih
      refine ⟨p * u, hmul _ _ _ hp hu1, q * u, hmul _ _ _ hq hu1, ?_, ?_⟩
      · rw [map_mul]; exact mul_ne_zero h1 hu2
      · rw [map_mul, map_mul, h2, mul_assoc]
  choose! k hk using hbir
  set K := S.sup k with hK
  have hK' : ∀ Z ∈ S, ∃ p ∈ M (K + 1), ∃ q ∈ M (K + 1), (e Z q ≠ 0 ∧ e Z p = a Z * e Z q) ∧
      ∀ Z', Z' ≠ Z → e Z' p = 0 ∧ e Z' q = 0 := by
    intro Z hZ
    have hle : k Z ≤ K := Finset.le_sup hZ
    have := hup Z hZ (k Z) (K + 1 - k Z) (hk Z hZ)
    rw [show k Z + (K + 1 - k Z) = K + 1 by omega] at this
    obtain ⟨p, hp, q, hq, h1, h2⟩ := this
    obtain ⟨p', hp', h3, h4⟩ := hsplit Z _ p hp
    obtain ⟨q', hq', h5, h6⟩ := hsplit Z _ q hq
    exact ⟨p', hp', q', hq', ⟨by rwa [h5], by rw [h3, h5, h2]⟩, fun Z' hZ' => ⟨h4 Z' hZ', h6 Z' hZ'⟩⟩
  choose! p hp q hq h1 h2 using hK'
  refine ⟨K, ∑ Z ∈ S, p Z, sum_mem hp, ∑ Z ∈ S, q Z, sum_mem hq, fun Z hZ => ?_⟩
  have ep : e Z (∑ Z ∈ S, p Z) = e Z (p Z) := by
    rw [map_sum]
    exact Finset.sum_eq_single_of_mem Z hZ fun b hb hne => (h2 b hb Z hne.symm).1
  have eq : e Z (∑ Z ∈ S, q Z) = e Z (q Z) := by
    rw [map_sum]
    exact Finset.sum_eq_single_of_mem Z hZ fun b hb hne => (h2 b hb Z hne.symm).2
  rw [ep, eq]
  exact h1 Z hZ
end GlobalTheory.ValZeroSection
