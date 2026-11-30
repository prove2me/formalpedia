-- Prove2me | Theorems.hex_15.hex_12.Thm_LateralTheory_Q_SDetectCut_frob_fix
-- name    : LateralTheory.Q.SDetectCut.frob_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:43:44.304289+00:00
-- url     : https://prove2.me/theorems/15120c51-5682-54cc-8284-2afe350800b4
-- title:
--   SDetect Cut: frob fix
-- statement:
--   The SDetect Cut construction uses the frob fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean#L43-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CyclotomicDiscriminants/SDetectCut.lean#L43-L99

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a9.hex_17.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SDetectCut
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SDetectCut
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
omit [NumberField F]

theorem LateralTheory.Q.SDetectCut.frob_fix {v : HeightOneSpectrum (𝓞 F)} {B : ValuationSubring Ω} (hB : IsPlaceOver B v) {N : ℕ} (hN : N ≠ 0)
    {σ : G F Ω} (hσ : IsFrob B N σ) {q : ℕ} (hq0 : q ≠ 0) (hq : (q : 𝓞 F) ∉ v.asIdeal) {ζ : 𝓞 F}
    (hζ : IsPrimitiveRoot ζ q) {β : F} {x : Ω} (hx : x ^ q = algebraMap F Ω β) {a b t : 𝓞 F}
    (hb : b ∉ v.asIdeal) (ht : t ∉ v.asIdeal) (hab : β * b = a) (hc : a - t ^ q * b ∈ v.asIdeal) : σ x = x := by sorry
