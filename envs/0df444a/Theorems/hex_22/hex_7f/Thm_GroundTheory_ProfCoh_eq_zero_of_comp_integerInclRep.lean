-- Prove2me | Theorems.hex_22.hex_7f.Thm_GroundTheory_ProfCoh_eq_zero_of_comp_integerInclRep
-- name    : GroundTheory.ProfCoh.eq_zero_of_comp_integerInclRep
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:16.662806+00:00
-- url     : https://prove2.me/theorems/227fc977-b9d6-57ae-9f45-9f8c53cacbb3
-- title:
--   Prof Coh: eq zero of comp integer Incl Rep
-- statement:
--   The Prof Coh construction uses the eq zero of comp integer Incl Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L276-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleCohomology/SDecomposition.lean#L276-L278

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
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
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

theorem GroundTheory.ProfCoh.eq_zero_of_comp_integerInclRep {v : HeightOneSpectrum (𝓞 K)} {X : Rep ℤ Gal(L/K)}
    (f : X ⟶ Rep.of (integerUnitsAboveRep L v)) (hf : f ≫ integerInclRep v = 0) : f = 0 := by sorry
