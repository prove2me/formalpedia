-- Prove2me | Theorems.hex_1f.hex_83.Thm_Formalism_MainNotions_InterlacingSignCuts_sRowForm_of_levelEst
-- name    : Formalism.MainNotions.InterlacingSignCuts.sRowForm_of_levelEst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:02:27.830583+00:00
-- url     : https://prove2.me/theorems/1f8319e2-54b0-55ae-901f-5a552ac6ffbb
-- title:
--   Interlacing Sign Cuts: s Row Form of level Est
-- statement:
--   The Interlacing Sign Cuts construction uses the s Row Form of level Est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OscillatoryIntegralBounds.lean#L6296-L6327
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/OscillatoryIntegralBounds.lean#L6296-L6327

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

theorem Formalism.MainNotions.InterlacingSignCuts.sRowForm_of_levelEst (K : ℕ) (hK : 4 ≤ K) (C4 : ℝ) (hC4 : 1 ≤ C4) : ∃ C0 C' C : ℝ, 1 ≤ C0 ∧
    ∀ (D : D7) (C1 C2 N T T' : ℝ) (δ : D.host.E) (x : D.what₂.Tau → LocalDataRealPlace D) (L : LatticeDataWithDual D) (Kd : KernelData D)
      (Lv : ℕ → AddSubgroup D.host.E), ArithAx D L Kd → SzOK D C1 C2 N T T' δ x L Lv →
      C' ≤ ThS D C1 C2 N T T' δ x L → (D.R.rS : ℝ) * (C0 / ThS D C1 C2 N T T' δ x L) ^ D.R.f ≤ 1 →
      ∀ (HSv : D.what₂.Tau → Type) (ip : ∀ v, HSv v → HSv v → ℂ), (∀ v, PSDK (ip v)) →
      ∀ (n : Point D.host.E (D.R.rS + 1) → ℝ) (ι : Type) (c : ι → Point D.host.E (D.R.rS + 1) → ℂ)
        (V : ∀ v, Point D.host.E (D.R.rS + 1) → HSv v), RowsAx HSv ip (Kd.K (D.R.rS + 1)) n c V →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Wv : Point D.host.E (D.R.rS + 1) → H),
        (∀ p q, ⟪Wv p, Wv q⟫_ℂ = ((Real.sqrt (n q) : ℝ) : ℂ) * ((Real.sqrt (n p) : ℝ) : ℂ) * ∏ v, ip v (V v q) (V v p)) →
      ∀ (Wd : Type) [Fintype Wd] (len : Wd → ℕ)
        (Pat1 : Type) (pat1 : ℕ → D.host.E → Pat1) (pat3 : ℕ → ℕ → D.host.E → D.host.E → (D.what₂.Tau → Option Bool))
        (Φ : ℝ → Wd → Pt D.host.E → H)
        (tr : ℝ → ℕ → Wd → Finset (Pt D.host.E) → (Pt D.host.E → Pt D.host.E → ℂ) → D.host.E → ℂ)
        (w0 : Wd) (jn : ℝ),
        (∀ eps : ℝ, 0 < eps → ∀ i ∈ Icc 1 (D.R.rS + 1),
          LevelEst len K (taData D L Kd Lv) (Φ eps) (tr eps i) (pat1 i) (pat3 i) (prof1 D C1 C2 N T T' δ x K i)
            (prof3 D C1 C2 N T T' δ x K i) (bdB D C1 C2 N T T' δ x L C4 i) i) →
        (∀ w, len w ≤ 4 * K * (D.R.rS + 1) → Tendsto (fun eps => ‖Φ eps w []‖ ^ 2) (𝓝[>] 0) (𝓝 jn)) →
        len w0 = 0 →
        (∀ p, IsPt (D.R.rS + 1) p → ∀ᶠ eps in 𝓝[>] (0 : ℝ), Φ eps w0 p = Wv (ph (D.R.rS + 1) p)) →
        SRowForm HSv ip n c V ≤ ENNReal.ofReal
          ((1 + C * ((D.R.rS : ℝ) + 1) * (C0 / ThS D C1 C2 N T T' δ x L) ^ D.R.f) *
            (∏ i ∈ Icc 1 (D.R.rS + 1), (1 + Kd.e i)) * jn) := by sorry
