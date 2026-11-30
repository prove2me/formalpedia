-- Prove2me | Theorems.hex_35.hex_34.Thm_GlobalTheory_TamCnt_LocLift_secM_sub_one_mem
-- name    : GlobalTheory.TamCnt.LocLift.secM_sub_one_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:30:02.116066+00:00
-- url     : https://prove2.me/theorems/3534b4a4-13e7-5199-b303-4f5a01bbf57c
-- title:
--   Loc Lift: sec M sub one mem
-- statement:
--   The Loc Lift construction uses the sec M sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCongruenceHomSurjective.lean#L156-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalCongruenceHomSurjective.lean#L156-L163

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_98.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCongruenceHomSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt GlobalTheory.TamCnt.LocLift
open MassDataLevelSSteps.EvalVW MassDataLevelSSteps.EvalVSpec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {M : ℕ}

theorem GlobalTheory.TamCnt.LocLift.secM_sub_one_mem (v : HeightOneSpectrum (𝓞 F)) (A : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E))
    (L L' : Set (Fin M → E)) (hA : ∀ y ∈ compLat v L, (A - 1) *ᵥ y ∈ compLat v L') :
    ∀ y ∈ latHat F E L, (secM (singleL v) A - 1) *ᵥ y ∈ latHat F E L' := by sorry
