-- Prove2me | Theorems.hex_3f.hex_ab.Thm_GlobalTheory_CechKS_eval_eq_zero
-- name    : GlobalTheory.CechKS.eval_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:16:32.249484+00:00
-- url     : https://prove2.me/theorems/3fabdee4-d7f5-5e35-83a1-f0f84f883f4e
-- title:
--   Cech KS: eval eq zero
-- statement:
--   The Cech KS construction uses the eval eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamPairingPullback.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamPairingPullback.lean#L64-L80

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_f9.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueValueAbelianSchemeField
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_e1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftsOfCechKodairaSpencerDeformationStatement
import Definitions.hex_64.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EpsilonPartDeformationFormClassEqCoboundaryOfLifStatement
import Definitions.hex_07.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstOrderDeformationFormLiftValuesSubStatement
import Definitions.hex_29.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantFormsStatement
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeformationClassPullbackEqConstantAddEpsStatement
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechRepresentativeChernClassTangentValueStatement
import Definitions.hex_6b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineClassMemHodgeFiltrationOfCechRepZeroStatement
import Definitions.hex_4c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPairingPullback
import Theorems.hex_ca.hex_b2.Thm_GlobalTheory_IsRatioFamily_eval_eq_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
open TopologicalSpace
open GlobalTheory GlobalTheory.CechKS

theorem GlobalTheory.CechKS.eval_eq_zero {K M I : Type*} [Field K] [AddCommGroup M] [Module K M] [Fintype I] {n : ℕ}
    (f k : Module.Dual K M) (b x : M) (c : I → M) (θ : Matrix (Fin n) (Fin n) K) (hb : Fin n → Module.Dual K M)
    (α p : Fin n → K) (t : Fin n → I → K) (e4 : ∀ a, hb a x = α a) (e5 : ∀ b, p b = ∑ k, f (c k) * t b k)
    (e1 : f (b + ∑ a, ∑ b, (θ a b * α a) • ∑ k, t b k • c k) = 0)
    (e2 : (TrivSqZeroExt.inl (f x) + TrivSqZeroExt.inr (k x) : DualNumber K) +
      (DualNumber.eps : DualNumber K) • (TrivSqZeroExt.inl (f b) + TrivSqZeroExt.inr (k b) : DualNumber K) = 0) :
    (k - ∑ a, (∑ b, θ a b * p b) • hb a) x = 0 := by sorry
