-- Prove2me | solution 1 for LevelTowerAlt.N1.geoNum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:05.247124+00:00
-- url     : https://prove2.me/submissions/e4667cec-75bf-4236-adc7-826c114dde10

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_0e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitSectionDivisorEq
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_40.hex_77.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NefFibresScaledLattice
import Theorems.hex_f9.hex_48.Thm_LevelTowerAlt_N1_homog_sub
import Theorems.hex_6a.hex_f4.Thm_LevelTowerAlt_N1_exists_rep
import Theorems.hex_23.hex_c6.Thm_LevelTowerAlt_N1_geoNum_one_add
import Theorems.hex_9d.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Flat_cycles_eq_of_isUnitSec
import Theorems.hex_5c.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_prime_charOf_of_ne_zero
import Theorems.hex_a0.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_X
import Theorems.hex_9f.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_mul
import Theorems.hex_3f.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_coord_iff
import Theorems.hex_19.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_full_8d5f762e8d7e
import Theorems.hex_d3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_full_ac03394930d4
import Theorems.hex_a9.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_full_b68354a103bc
import Theorems.hex_58.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_full_6e6f900afb9f
import Theorems.hex_ae.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_full_3e83791d07cb
import Theorems.hex_88.hex_59.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_full_1ae94674fa8c
import Theorems.hex_5c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_full_b71e103d3043
import Theorems.hex_56.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_full_2dd95aaf6200
import Theorems.hex_3c.hex_72.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_full_86bdbec1ad71
import Theorems.hex_8c.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_full_0f663b3745c8
import Theorems.hex_36.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbEventuallyPoly_full_5a5c38a32bde
import Theorems.hex_3a.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_full_0f2f0f58e172
import Theorems.hex_6f.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_full_5ed47ff014e6
import Theorems.hex_d0.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_full_4432b4029401
import Theorems.hex_17.hex_08.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_full_6df51af375e0
import Theorems.hex_b1.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_full_445a4fc5d4ad
import Theorems.hex_17.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_full_f0ce13bb1efa
import Theorems.hex_4e.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_full_8f84846f6911
import Theorems.hex_e5.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_full_6a25c94c4fbb
import Theorems.hex_c3.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_full_d8fe33f0d33f
import Theorems.hex_1e.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_full_9a265befc0bd
import Theorems.hex_be.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_full_8a29ddac6ae8
import Theorems.hex_f2.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_full_ddb66bf62e3b
import Theorems.hex_a0.hex_04.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_full_43857f204b40
import Theorems.hex_bd.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaContracted_full_172c369c81be
import Theorems.hex_15.hex_89.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_full_0a5670f550c6
import Theorems.hex_83.hex_15.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_full_6877e7527e38
import Theorems.hex_12.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_full_0c9654587864
import Theorems.hex_0b.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_full_d903e62f16ff
import Theorems.hex_6e.hex_47.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_full_96f7f7138ed3
import Theorems.hex_65.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_full_2a21a1de630e
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_21.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_GeoNumCut_full_a95c6114503d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open LevelTowerAlt
open LevelTowerAlt.N1
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
namespace LevelTowerAlt.N1
theorem _root_.solution (y : (Σ k, J k) → Ω) (lam : Ω) (hl : lam ≠ 0) (b : K → ℤ)
    (h : ∀ c : ∀ k, J k, (∀ k, y ⟨k, c k⟩ ≠ 0) → lam * ∏ k, y ⟨k, c k⟩ ^ (-b k) ∈ (dh y c).range ∧
      (lam * ∏ k, y ⟨k, c k⟩ ^ (-b k))⁻¹ ∈ (dh y c).range)
    (W : Ideal (MRing J)) (hW : IsMultiProjPrime W) (hP : mCoordIdeal y ≤ W) (hch : charOf W ≠ 0)
    (hdim : ringKrullDim (MRing J ⧸ W) = ((1 + Fintype.card K : ℕ) : WithBot ℕ∞)) :
    geoNum 1 W (fun _ => b) = 0 := by
  classical
  have rep : ∀ U : Ideal (MRing J), U.IsPrime → mCoordIdeal y ≤ U → IsRelevant U →
      ∃ (F G : MRing J) (dF dG : K → ℕ), IsMultiHomog F dF ∧ IsMultiHomog G dG ∧ (∀ k, (dF k : ℤ) = dG k + b k) ∧
      aeval y F = lam * aeval y G ∧ F ∉ U ∧ G ∉ U := by
    intro U hU hPU hr
    choose c hc using hr
    have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 => hc k (hPU ((mem_coord_iff y (homog_X ⟨k, c k⟩)).2 (by simpa using h0)))
    obtain ⟨F, G, dF, dG, h1, h2, h3, h4, h5⟩ := exists_rep y c hy lam hl b (h c hy).1 (h c hy).2
    exact ⟨F, G, dF, dG, h1, h2, h3, h4, h5 U hU hPU hc⟩
  obtain ⟨F, G, dF, dG, hF, hG, hd, hFG, hFW, hGW⟩ := rep W hW.1 hP hW.2.2
  have hu : Flat.IsUnitSec W F G := by
    intro U hU hWU hr
    obtain ⟨F', G', dF', dG', hF', hG', hd', hFG', hFU, hGU⟩ := rep U hU (hP.trans hWU) hr
    refine ⟨G', F', hGU, hFU, hP ?_⟩
    have e : dF' + dG = dG' + dF := funext fun k => by
      have := hd k; have := hd' k; simp only [Pi.add_apply]; omega
    rw [mem_coord_iff y (homog_sub (homog_mul hG' hF) (e ▸ homog_mul hF' hG)), map_sub, map_mul, map_mul, hFG, hFG']
    ring
  obtain ⟨hs, hm, -⟩ := Flat.cycles_eq_of_isUnitSec K J W F G hu
  have hp := PB.prime_charOf_of_ne_zero hW.1 hch
  have hD : ∀ (d : K → ℕ) (s : MRing J), IsMultiHomog s d → s ∉ W →
      geoNum 1 W (fun _ => fun k => (d k : ℤ)) =
        ∑ᶠ U ∈ divSupp W s, (multAt (W ⊔ Ideal.span {s}) U : ℤ) * geoNum 0 U (Fin.elim0 : Fin 0 → K → ℤ) := by
    intro d s hs hsW
    have hcut := GroundTheory.Heights₂.Heights.Inter.GeoNumCut.full K J W 0 Fin.elim0 d s hW hp (by rw [hdim]) hs hsW
    have hsn : (Fin.snoc (Fin.elim0 : Fin 0 → K → ℤ) (fun k => (d k : ℤ)) : Fin 1 → K → ℤ) =
        fun _ => fun k => (d k : ℤ) := by
      funext i
      rw [Fin.fin_one_eq_zero i]
      simp [Fin.snoc]
    rwa [hsn] at hcut
  have e1 : geoNum 1 W (fun _ => fun k => (dF k : ℤ)) = geoNum 1 W (fun _ => fun k => (dG k : ℤ)) := by
    rw [hD dF F hF hFW, hD dG G hG hGW, ← hs]
    exact finsum_mem_congr rfl fun U hU => by rw [hm U hU]
  have e2 : (fun k => (dF k : ℤ)) = (fun k => (dG k : ℤ)) + b := funext hd
  rw [e2, geoNum_one_add] at e1
  linarith
end LevelTowerAlt.N1
