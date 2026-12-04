-- Prove2me | Theorems.hex_36.hex_e8.Thm_Formalism_MainNotions_BridgeRowsGenus_cyc_unimodAt
-- name    : Formalism.MainNotions.BridgeRowsGenus.cyc_unimodAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:44.37706+00:00
-- url     : https://prove2.me/theorems/36e8ff0f-e157-5655-aede-d0ab8cc8b64b
-- title:
--   Bridge Rows Genus: cyc unimod At
-- statement:
--   The Bridge Rows Genus construction uses the cyc unimod At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfCyclic.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/RowsOneGenusOfCyclic.lean#L37-L60

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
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

theorem Formalism.MainNotions.BridgeRowsGenus.cyc_unimodAt (h : V →ₗ⋆[E] V →ₗ[E] E) (T : ℕ) (L : Submodule (𝓞 E) V) (hL : IsCycT h T L)
    (p : Ideal (𝓞 E)) (hTp : ((T : ℕ) : 𝓞 E) ∉ p) : IsUnimodularAt h p L := by sorry
