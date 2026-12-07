-- Prove2me | Theorems.hex_02.hex_4f.Thm_PositivityTheory_ThKF0_Resc_ug_smul
-- name    : PositivityTheory.ThKF0.Resc.ug_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:53:05.390809+00:00
-- url     : https://prove2.me/theorems/024f41f3-f780-5373-a705-21a68981188b
-- title:
--   Resc: ug smul
-- statement:
--   The Resc construction uses the ug smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepRationalDarbouxFixesThetaDistribution.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepRationalDarbouxFixesThetaDistribution.lean#L16-L21

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e3.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumTensorProductStatement
import Definitions.hex_b2.hex_20.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EqZeroOfTheta
import Definitions.hex_6c.hex_c6.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalDarbouxFixesThetaDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Resc
variable {R : Type} [CommRing R] {K : Type} [CommRing K] [Algebra R K] {c : K →ₐ[R] K}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem PositivityTheory.ThKF0.Resc.ug_smul {v : K} (hv : IsUnit v) (J : Matrix β β K) : UG c (v • J) = UG c J := by sorry
