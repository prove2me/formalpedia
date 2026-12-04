-- Prove2me | Theorems.hex_03.hex_e3.Thm_GlobalTheory_GO_PlWitt_Good_ov
-- name    : GlobalTheory.GO.PlWitt.Good.ov
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:50.702796+00:00
-- url     : https://prove2.me/theorems/03e3eda5-3486-5e6a-882a-b9e279b0b6d7
-- title:
--   Good: ov
-- statement:
--   The Good construction uses the ov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean#L285-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlTieOfInertCore.lean#L285-L293

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_76.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionRingFrobeniusAlgebraMap
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Definitions.hex_d4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfInertCore
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
set_option linter.style.haveILetI false
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.PlWitt
variable {E : Type} [Field E] [NumberField E] (p : ℕ) [hp : Fact p.Prime]
variable {p} {n : ℕ}
variable {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n}
variable {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [IsFractionRing O Kf]
variable {ι : Qn p n →+* Kf} {j : Wn p n →+* O}
omit [NumberField E]

theorem GlobalTheory.GO.PlWitt.Good.ov (h : Good Q i) (hO : (p : O) ∈ maximalIdeal O) (hι : ∀ x, ι (algebraMap _ _ x) = algebraMap O Kf (j x))
    (s : ℕ) {ψ : E →+* Kf} (hψ : ∀ x, ψ x = ι ((Fr p n ^ s) (i x))) : Ov O ψ Q := by sorry
