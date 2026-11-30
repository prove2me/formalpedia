-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.sRowForm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:47:18.003009+00:00
-- url     : https://prove2.me/submissions/95f70e15-02dc-421d-8959-a099d310becd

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
import Theorems.hex_66.hex_f4.Thm_Formalism_MainNotions_InterlacingSignCuts_rows_le
import Theorems.hex_b4.hex_16.Thm_Formalism_MainNotions_InterlacingSignCuts_norm_places

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ComplexOrder InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
open Formalism.MainNotions.S
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution {ι P Tau : Type} [Fintype Tau] {HSv : Tau → Type} (ip : ∀ v, HSv v → HSv v → ℂ) (hip : ∀ v, PSDK (ip v))
    (n : P → ℝ) (c : ι → P → ℂ) (V : ∀ v, P → HSv v) (W : P → H)
    (hW : ∀ p q, ⟪W p, W q⟫_ℂ = ((Real.sqrt (n q) : ℝ) : ℂ) * ((Real.sqrt (n p) : ℝ) : ℂ) * ∏ v, ip v (V v q) (V v p))
    (hs : ∀ ρ, Summable (fun h => ‖c ρ h‖ * Real.sqrt (n h) * ∏ v, Real.sqrt (ip v (V v h) (V v h)).re)) (B : ℝ)
    (hB : ∀ R : Finset ι, ∑ ρ ∈ R, ‖∑' h, c ρ h • W h‖ ^ 2 ≤ B) :
    SRowForm HSv ip n c V ≤ ENNReal.ofReal B := by
  have hs' : ∀ ρ, Summable fun h => ‖c ρ h‖ * ‖W h‖ := fun ρ => by
    refine (hs ρ).congr fun h => ?_
    rw [norm_places ip hip n V W hW h, mul_assoc]
  refine le_of_eq_of_le ?_ (rows_le c W hs' B hB)
  unfold SRowForm
  refine tsum_congr fun ρ => ?_
  congr 2
  refine tsum_congr fun q => ?_
  rw [hW q.2 q.1]
  push_cast
  ring
end Formalism.MainNotions.InterlacingSignCuts
