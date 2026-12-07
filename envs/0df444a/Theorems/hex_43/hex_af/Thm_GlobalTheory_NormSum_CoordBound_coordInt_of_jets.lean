-- Prove2me | Theorems.hex_43.hex_af.Thm_GlobalTheory_NormSum_CoordBound_coordInt_of_jets
-- name    : GlobalTheory.NormSum.CoordBound.coordInt_of_jets
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:49:27.383168+00:00
-- url     : https://prove2.me/theorems/43af19e4-bc5d-5feb-89a2-473ff47722df
-- title:
--   Coord Bound: coord Int of jets
-- statement:
--   The Coord Bound construction uses the coord Int of jets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordIntOfJets.lean#L94-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordIntOfJets.lean#L94-L174

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Definitions.hex_b1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairNormPadicValuationBound
import Definitions.hex_b6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordIntOfJets
import Theorems.hex_2d.hex_cf.Thm_Formalism_BasicNotions_DGamMink_padicValNat
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_T_jets_torsion_translates_cm_theta_product

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.CoordBound
set_option maxHeartbeats 1000000
open GlobalTheory.NormVal

theorem GlobalTheory.NormSum.CoordBound.coordInt_of_jets (hJ : type_of% @GlobalTheory.T.jets_torsion_translates_cm_theta_product) (D : D7) (hI : Inp D) (S : Finset ℕ) (dl : ℕ → ℝ) (hL : Letters D S dl) (Q N : ℕ) (B : ℝ)
    (hQ : GoodLevel D Q) (_hB : 0 ≤ B) :
    CoordInt D N B Q (fun p => (padicValNat p (8 ^ (4 * fF D * N) * (8 * fF D * N).factorial) : ℝ) +
      4 * fF D * N * B * (dl p + (if p = D.host.d then 1 / 4 else 0) + (padicValNat p Q : ℝ)) +
      4 * (N : ℝ) ^ 2 * (padicValNat p Q : ℝ)) := by sorry
