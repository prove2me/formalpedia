-- Prove2me | Theorems.hex_39.hex_70.Thm_GlobalTheory_ThK_DescB_Nondeg_levi_mul
-- name    : GlobalTheory.ThK.DescB.Nondeg.levi_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T04:56:15.814624+00:00
-- url     : https://prove2.me/theorems/3970f0f0-5a06-5c1a-9b9a-7a83693c56f1
-- title:
--   Nondeg: levi mul
-- statement:
--   The Nondeg construction uses the levi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleIsotropicTowerStepTen.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleIsotropicTowerStepTen.lean#L43-L52

import Mathlib
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_c8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneIntegralSkewHermitianTwist
import Definitions.hex_24.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIntegralScalar
import Definitions.hex_11.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTwoLaws
import Definitions.hex_97.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentHaarFundamentalDomainExistsStatement
import Definitions.hex_77.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFormStatement
import Definitions.hex_d6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementDetStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegralBisStatement
import Definitions.hex_8e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleIsotropicTowerStepTen
import Theorems.hex_65.hex_45.Thm_GlobalTheory_LeviLine_levi_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.Nondeg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.DescB.Nondeg.levi_mul {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {a b : UA σ Y₁.J}
    {m m' : UA σ Y.J} (ha : IsLevi (W₁ := Y₁) H 1 a m) (hb : IsLevi (W₁ := Y₁) H 1 b m') :
    IsLevi (W₁ := Y₁) H 1 (a * b) (m * m') := by sorry
