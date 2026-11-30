-- Prove2me | Theorems.hex_46.hex_7f.Thm_GroundTheory_ProfCoh_isZero_cohomology_integerUnitsAboveRep
-- name    : GroundTheory.ProfCoh.isZero_cohomology_integerUnitsAboveRep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:35:16.176563+00:00
-- url     : https://prove2.me/theorems/467f2fa2-4942-5615-a550-bfd99294fc69
-- title:
--   Prof Coh: is Zero cohomology integer Units Above Rep
-- statement:
--   The Prof Coh construction uses the is Zero cohomology integer Units Above Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Integral.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/Integral.lean#L84-L86

import Mathlib
import Definitions.hex_c7.hex_6b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_IntegerUnits
import Definitions.hex_c4.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Finite
import Definitions.hex_22.hex_2a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Unramified
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))
variable (w : PlacesOver L v)
variable [IsGalois K L]

theorem GroundTheory.ProfCoh.isZero_cohomology_integerUnitsAboveRep (he : w.1.asIdeal.ramificationIdx (𝓞 K) = 1)
    {n : ℕ} (hn : 1 ≤ n) : IsZero (cohomology (Rep.of (integerUnitsAboveRep L v)) n) := by sorry
