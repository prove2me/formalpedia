-- Prove2me | Theorems.hex_36.hex_1d.Thm_GlobalTheory_HypPairLat_form_smul_right
-- name    : GlobalTheory.HypPairLat.form_smul_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:17:06.841175+00:00
-- url     : https://prove2.me/theorems/361de401-cd6b-5826-8f52-767c3a7269da
-- title:
--   Hyp Pair Lat: form smul right
-- statement:
--   The Hyp Pair Lat construction uses the form smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPairSelfDualLatticeIsotropic.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPairSelfDualLatticeIsotropic.lean#L20-L23

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_f1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionHermitianLinearFormFgModuleStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicDualPartnerSelfDualHermitianLattiStatement
import Definitions.hex_b9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualHermitianLatticeExistsNonzeroPairingStatement
import Definitions.hex_a1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitEmbeddingIntegralAndMaximalIdealStatement
import Definitions.hex_76.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximalsStatement
import Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
import Theorems.hex_42.hex_98.Thm_GlobalTheory_TraceCorrection_form_smul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.HypPairLat

theorem GlobalTheory.HypPairLat.form_smul_right {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (c : E) (z w : Fin n → E) : form σ J z (c • w) = σ c * form σ J z w := by sorry
