-- Prove2me | Theorems.hex_0c.hex_66.Thm_GlobalTheory_FrameCongApprox_exists_depth
-- name    : GlobalTheory.FrameCongApprox.exists_depth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T16:55:26.60596+00:00
-- url     : https://prove2.me/theorems/0c6629db-90be-561c-a508-b126153aec0c
-- title:
--   Frame Cong Approx: exists depth
-- statement:
--   The Frame Cong Approx construction uses the exists depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorSameCouplingCosetAllBadPrimes.lean#L17-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsVectorSameCouplingCosetAllBadPrimes.lean#L17-L27

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_cf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsVectorSameCouplingCosetAllBadPrimes
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FrameCongApprox
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.FrameCongApprox.exists_depth (P : HeightOneSpectrum (𝓞 E)) {w : 𝓞 E} (hw : w ≠ 0) :
    ∃ k : ℕ, ∀ z : 𝓞 E, z ∈ P.asIdeal ^ k →
      IntAt P (algebraMap (𝓞 E) E z / algebraMap (𝓞 E) E w) := by sorry
