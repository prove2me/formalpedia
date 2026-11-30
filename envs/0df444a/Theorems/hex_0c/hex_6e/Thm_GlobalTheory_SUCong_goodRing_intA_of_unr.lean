-- Prove2me | Theorems.hex_0c.hex_6e.Thm_GlobalTheory_SUCong_goodRing_intA_of_unr
-- name    : GlobalTheory.SUCong.goodRing_intA_of_unr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:16:18.063743+00:00
-- url     : https://prove2.me/theorems/0c6edf53-2744-5acb-adb4-9409c49d4206
-- title:
--   SUCong: good Ring int A of unr
-- statement:
--   The SUCong construction uses the good Ring int A of unr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingGoodAtUniformizer.lean#L386-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingGoodAtUniformizer.lean#L386-L401

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGoodAtUniformizer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUCong
open GlobalTheory.SUCong.RingUnr

theorem GlobalTheory.SUCong.goodRing_intA_of_unr : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E →
    ∀ (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (π : 𝓞 (maximalRealSubfield E)),
      π ∈ v.asIdeal → π ∉ v.asIdeal ^ 2 →
      GoodRing (intA (E := E) v) (sigR (Fv (maximalRealSubfield E) v) (IsCMField.complexConj E).toAlgHom)
        ((1 : Fv (maximalRealSubfield E) v) ⊗ₜ[maximalRealSubfield E]
          algebraMap (maximalRealSubfield E) E (π : maximalRealSubfield E)) (Ideal.absNorm v.asIdeal) := by sorry
