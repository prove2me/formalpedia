-- Prove2me | Theorems.hex_40.hex_0c.Thm_GlobalTheory_EtC_GalSec_tailG_cons_one
-- name    : GlobalTheory.EtC.GalSec.tailG_cons_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T15:30:04.16373+00:00
-- url     : https://prove2.me/theorems/400c9eb1-12bc-5a94-89da-550a46b6d082
-- title:
--   Gal Sec: tail G cons one
-- statement:
--   The Gal Sec construction uses the tail G cons one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisDescentFreeSheafCechLevelSepClosure.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisDescentFreeSheafCechLevelSepClosure.lean#L77-L80

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijectiveStatement
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_cc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisLocallyConstantTupleRingTensorPowerUniversStatement
import Definitions.hex_8a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsLimitWidePullbackStatement
import Definitions.hex_27.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecLocallyConstantStatement
import Definitions.hex_d5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisActionFinitarySheafSectionLocallyConstantStatement
import Definitions.hex_43.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentFreeSheafCechLevelSepClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open Simplicial
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GalSec

theorem GlobalTheory.EtC.GalSec.tailG_cons_one (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (k : ℕ) (g : Fin k → (Ω ≃ₐ[K] Ω)) :
    tailG K Ω k (Fin.cons 1 g) = g := by sorry
