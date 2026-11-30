-- Prove2me | Theorems.hex_13.hex_a4.Thm_GlobalTheory_SUCong_RingUnr_div_mem_of_lt
-- name    : GlobalTheory.SUCong.RingUnr.div_mem_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:16:16.443749+00:00
-- url     : https://prove2.me/theorems/13a49781-64c9-52bd-bcbc-428939f12758
-- title:
--   Ring Unr: div mem of lt
-- statement:
--   The Ring Unr construction uses the div mem of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingGoodAtUniformizer.lean#L244-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingGoodAtUniformizer.lean#L244-L250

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
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.RingUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F))
local notation "A" => Fv F v ⊗[F] E
local notation "O" => v.adicCompletionIntegers F

theorem GlobalTheory.SUCong.RingUnr.div_mem_of_lt {π : 𝓞 F} (hπ1 : π ∈ v.asIdeal) (hπ2 : π ∉ v.asIdeal ^ 2) {c : Fv F v}
    (hc : Valued.v c < 1) : c * (algebraMap F (Fv F v) (π : F))⁻¹ ∈ O := by sorry
