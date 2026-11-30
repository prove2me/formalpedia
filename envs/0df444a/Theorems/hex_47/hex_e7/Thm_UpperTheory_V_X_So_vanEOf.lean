-- Prove2me | Theorems.hex_47.hex_e7.Thm_UpperTheory_V_X_So_vanEOf
-- name    : UpperTheory.V.X.So.vanEOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:30:39.160721+00:00
-- url     : https://prove2.me/theorems/47e789a9-d477-5cc7-b929-317a8686b0bb
-- title:
--   So: van EOf
-- statement:
--   The So construction uses the van EOf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoVanEOf.lean#L27-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/SoVanEOf.lean#L27-L111

import Definitions.hex_39.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoLine
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_35.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_SoVanEOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.X

theorem UpperTheory.V.X.So.vanEOf :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] (G Γ ι : Type) [Group G] [Group Γ] [TopologicalSpace G] [TopologicalSpace Γ] (F : UnitaryThreeInertia.Frame O G Γ ι), (∀ j : ℤ, j ≤ 0 → ∀ s : ℕ, LineVan F j (lineChar F j s)) → F.VanE := by sorry
