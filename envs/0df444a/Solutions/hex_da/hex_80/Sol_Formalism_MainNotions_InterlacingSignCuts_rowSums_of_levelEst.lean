-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.rowSums_of_levelEst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:04:24.72859+00:00
-- url     : https://prove2.me/submissions/2c17e8d6-c8fd-4153-b492-737eeb27c8b8

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_03.hex_38.Thm_Formalism_MainNotions_InterlacingSignCuts_f_pos
import Theorems.hex_73.hex_f2.Thm_Formalism_MainNotions_InterlacingSignCuts_axK_of_ArithAx
import Theorems.hex_d7.hex_21.Thm_Formalism_MainNotions_InterlacingSignCuts_axE_of_ArithAx
import Theorems.hex_80.hex_c1.Thm_Formalism_MainNotions_InterlacingSignCuts_arith_axiom_second_of_arith_axioms
import Theorems.hex_a0.hex_23.Thm_Formalism_MainNotions_InterlacingSignCuts_arith_axiom_thirteenth_of_arith_axioms
import Theorems.hex_0b.hex_bd.Thm_Formalism_MainNotions_InterlacingSignCuts_rows_of_KLE
import Theorems.hex_df.hex_02.Thm_Formalism_MainNotions_InterlacingSignCuts_levelSizes_of_ThS
import Theorems.hex_e1.hex_95.Thm_Formalism_FourierDecayAlt_P_theorem_a_reduction
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset Filter Topology
open scoped nonZeroDivisors ComplexConjugate ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.FourierDecayAlt.TA
attribute [local instance] Classical.propDecidable
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution (K : ℕ) (hK : 4 ≤ K) (C4 : ℝ) (hC4 : 1 ≤ C4) : ∃ C0 C' C : ℝ, 1 ≤ C0 ∧
    ∀ (D : D7) (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (Kd : KernelData D)
      (Lv : ℕ → AddSubgroup D.host.E), ArithAx D L Kd → SzOK D C1 C2 N T T' δ x L Lv →
      C' ≤ ThS D C1 C2 N T T' δ x L → (D.R.rS : ℝ) * (C0 / ThS D C1 C2 N T T' δ x L) ^ D.R.f ≤ 1 →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Wd : Type) [Fintype Wd] (len : Wd → ℕ)
        (Pat1 : Type) (pat1 : ℕ → D.host.E → Pat1) (pat3 : ℕ → ℕ → D.host.E → D.host.E → (D.what₂.Tau → Option Bool))
        (Φ : ℝ → Wd → Pt D.host.E → H)
        (tr : ℝ → ℕ → Wd → Finset (Pt D.host.E) → (Pt D.host.E → Pt D.host.E → ℂ) → D.host.E → ℂ)
        (w0 : Wd) (jn : ℝ) (ι : Type) (c : ι → Point D.host.E (D.R.rS + 1) → ℂ) (Wv : Point D.host.E (D.R.rS + 1) → H),
        (∀ eps : ℝ, 0 < eps → ∀ i ∈ Icc 1 (D.R.rS + 1),
          LevelEst len K (taData D L Kd Lv) (Φ eps) (tr eps i) (pat1 i) (pat3 i) (prof1 D C1 C2 N T T' δ x K i)
            (prof3 D C1 C2 N T T' δ x K i) (bdB D C1 C2 N T T' δ x L C4 i) i) →
        (∀ w, len w ≤ 4 * K * (D.R.rS + 1) → Tendsto (fun eps => ‖Φ eps w []‖ ^ 2) (𝓝[>] 0) (𝓝 jn)) →
        len w0 = 0 →
        (∀ p, IsPt (D.R.rS + 1) p → ∀ᶠ eps in 𝓝[>] (0 : ℝ), Φ eps w0 p = Wv (ph (D.R.rS + 1) p)) →
        (∀ R : Finset ι, KLE (fun p p' => ∑ ρ ∈ R, c ρ p * star (c ρ p')) (Kd.K (D.R.rS + 1))) →
        (∀ ρ, Summable fun h => ‖c ρ h‖ * ‖Wv h‖) →
        ∀ R : Finset ι, ∑ ρ ∈ R, ‖∑' h, c ρ h • Wv h‖ ^ 2 ≤
          (1 + C * ((D.R.rS : ℝ) + 1) * (C0 / ThS D C1 C2 N T T' δ x L) ^ D.R.f) *
            (∏ i ∈ Icc 1 (D.R.rS + 1), (1 + Kd.e i)) * jn := by
  obtain ⟨C0, hC01, hSz⟩ := levelSizes_of_ThS K hK C4 hC4
  obtain ⟨C', C, hTA⟩ := Formalism.FourierDecayAlt.P.theorem_a_reduction C0 hC01
  refine ⟨C0, max C' (max C0 5), C, hC01, ?_⟩
  intro D C1 C2 N T T' δ x L Kd Lv hAx hOK hΘ hr H _ _ _ Wd _ len Pat1 pat1 pat3 Φ tr w0 jn ι c Wv hEst hE hw0 hcut hrow hsum R
  have hΘ1 : C' ≤ ThS D C1 C2 N T T' δ x L := le_trans (le_max_left _ _) hΘ
  have hΘ2 : C0 ≤ ThS D C1 C2 N T T' δ x L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΘ
  have hΘ3 : 4 < ThS D C1 C2 N T T' δ x L :=
    lt_of_lt_of_le (by norm_num) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hΘ)
  obtain ⟨ep1, ep3, hLS⟩ := hSz D C1 C2 N T T' δ x L Kd Lv hAx hOK hΘ2 hΘ3
  have key := hTA D.host.E H Wd len K D.R.f (ThS D C1 C2 N T T' δ x L) (taData D L Kd Lv) Pat1 (D.what₂.Tau → Option Bool)
    pat1 pat3 (prof1 D C1 C2 N T T' δ x K) (prof3 D C1 C2 N T T' δ x K) (fun _ => ep1) (fun _ _ => ep3)
    (bdB D C1 C2 N T T' δ x L C4) Φ tr w0 (fun p => Wv (ph (D.R.rS + 1) p)) jn ι (fun ρ p => c ρ (ph (D.R.rS + 1) p))
    hK (f_pos D) hΘ1 hr (axK_of_ArithAx Lv hAx) (arith_axiom_second_of_arith_axioms Lv hAx) (arith_axiom_thirteenth_of_arith_axioms Lv hAx) (axE_of_ArithAx Lv hAx)
    hLS hEst hE hw0 hcut (fun P R hP => rows_of_KLE Lv c hrow P R hP)
    (fun ρ => ((ptEquiv (E := D.host.E) (D.R.rS + 1)).summable_iff (f := fun h => ‖c ρ h‖ * ‖Wv h‖)).2 (hsum ρ)) R
  refine le_of_eq_of_le ?_ key
  refine Finset.sum_congr rfl fun ρ _ => ?_
  congr 2
  exact ((ptEquiv (E := D.host.E) (D.R.rS + 1)).tsum_eq (fun h => c ρ h • Wv h)).symm
end Formalism.MainNotions.InterlacingSignCuts
