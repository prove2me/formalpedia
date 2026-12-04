-- Prove2me | Theorems.hex_13.hex_ee.Thm_Formalism_MainNotions_BridgeRowsGenus_cyc_star_int
-- name    : Formalism.MainNotions.BridgeRowsGenus.cyc_star_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:56:38.10586+00:00
-- url     : https://prove2.me/theorems/13ee41c3-adf2-52bb-b1ad-ba8c7198a178
-- title:
--   Bridge Rows Genus: cyc star int
-- statement:
--   The Bridge Rows Genus construction uses the cyc star int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfCyclic.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfCyclic.lean#L21-L24

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E]
  {V : Type} [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]

theorem Formalism.MainNotions.BridgeRowsGenus.cyc_star_int (o : 𝓞 E) : star (algebraMap (𝓞 E) E o) ∈ Set.range (algebraMap (𝓞 E) E) := by sorry
