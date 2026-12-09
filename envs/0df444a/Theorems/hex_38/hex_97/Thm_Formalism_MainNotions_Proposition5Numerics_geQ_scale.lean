-- Prove2me | Theorems.hex_38.hex_97.Thm_Formalism_MainNotions_Proposition5Numerics_geQ_scale
-- name    : Formalism.MainNotions.Proposition5Numerics.geQ_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T18:00:36.078633+00:00
-- url     : https://prove2.me/theorems/3897e6b6-e4e1-5f83-9ddb-6adaf95e3fe2
-- title:
--   Proposition5 Numerics: ge Q scale
-- statement:
--   The Proposition5 Numerics construction uses the ge Q scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/DecompositionOfThreeParts.lean#L121-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/DecompositionOfThreeParts.lean#L121-L137

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.Proposition5Numerics.geQ_scale (hp : p.Prime) (S : UniformizedDVR p O) (x : KK O) (κ Dn : ℕ) (hD : Dn ≠ 0) {t : ℝ}
    (hx : geQ (vK p x) t) :
    geQ (vK p ((p : KK O) ^ κ * x / (Dn : KK O))) (t + κ - (padicValNat p Dn : ℝ)) := by sorry
