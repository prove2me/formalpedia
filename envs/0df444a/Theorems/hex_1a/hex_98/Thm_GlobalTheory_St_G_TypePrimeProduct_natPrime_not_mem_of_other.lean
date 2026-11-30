-- Prove2me | Theorems.hex_1a.hex_98.Thm_GlobalTheory_St_G_TypePrimeProduct_natPrime_not_mem_of_other
-- name    : GlobalTheory.St.G.TypePrimeProduct.natPrime_not_mem_of_other
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T22:17:01.61734+00:00
-- url     : https://prove2.me/theorems/1a981a04-ea88-58fa-8642-fecbf216c390
-- title:
--   Type Prime Product: nat Prime not mem of other
-- statement:
--   The Type Prime Product construction uses the nat Prime not mem of other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UniformiserProductTypePrimes.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UniformiserProductTypePrimes.lean#L9-L22

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_e7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UniformiserProductTypePrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.TypePrimeProduct

theorem GlobalTheory.St.G.TypePrimeProduct.natPrime_not_mem_of_other (F : Type) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) : (q : 𝓞 F) ∉ v.asIdeal := by sorry
