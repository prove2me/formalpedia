-- Prove2me | Theorems.hex_3c.hex_8f.Thm_Formalism_MainNotions_N_KLat_uStd_mk
-- name    : Formalism.MainNotions.N.KLat.uStd_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:07.870189+00:00
-- url     : https://prove2.me/theorems/3c8f08d9-3f5a-51f5-aaec-8c95ab8b9b9d
-- title:
--   KLat: u Std mk
-- statement:
--   The KLat construction uses the u Std mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L230-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FgTopContinuousLinearMap.lean#L230-L237

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.N.KLat.uStd_mk (x : n → FractionRing O) :
    uStd (fun a => toKO O (x a)) = Submodule.Quotient.mk x := by sorry
