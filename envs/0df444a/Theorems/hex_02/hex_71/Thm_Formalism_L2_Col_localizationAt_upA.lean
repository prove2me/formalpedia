-- Prove2me | Theorems.hex_02.hex_71.Thm_Formalism_L2_Col_localizationAt_upA
-- name    : Formalism.L2.Col.localizationAt_upA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:12:40.228144+00:00
-- url     : https://prove2.me/theorems/0271a675-3796-5f63-b3f6-bafe0043c908
-- title:
--   Col: localization At up A
-- statement:
--   The Col construction uses the localization At up A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L49-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedUpDnA.lean#L49-L84

import Definitions.hex_3b.hex_18.Def_Formalism_LocalToGlobal_Columns_TiedUpDnLoc
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.UG
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.localizationAt_upA {P : HeightOneSpectrum (𝓞 E)} {q : 𝓞 E} (hq : q ∈ P.asIdeal) (hq2 : q ∉ P.asIdeal ^ 2)
    {N M : Submodule (𝓞 E) (Sp E n)} (hNM : N ≤ M) (hMN : M ≤ localization₂ P.asIdeal N) {x z : Sp E n} (hz : z ∈ M) {u : 𝓞 E}
    (hu : u ∉ P.asIdeal) (hx : x - u • z ∈ P.asIdeal • N) :
    localization₂ P.asIdeal (upA P.asIdeal N x) =
      localization₂ P.asIdeal (M ⊔ Submodule.span (𝓞 E) {(algebraMap (𝓞 E) E q)⁻¹ • z}) := by sorry
