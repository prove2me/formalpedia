-- Prove2me | Theorems.hex_2c.hex_6e.Thm_Formalism_MainNotions_N_KRowA_rDuO_cont
-- name    : Formalism.MainNotions.N.KRowA.rDuO_cont
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T18:55:49.650029+00:00
-- url     : https://prove2.me/theorems/2c6eb6c9-aecf-517b-b0a6-99fd89520025
-- title:
--   KRow A: r Du O cont
-- statement:
--   The KRow A construction uses the r Du O cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowLatticeFiniteFree.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RowLatticeFiniteFree.lean#L22-L32

import Definitions.hex_d3.hex_54.Def_Formalism_AdmissibleDesigns_IdempotentPartRepresentationAt
import Definitions.hex_74.hex_b5.Def_Formalism_AdmissibleDesigns_IdempotentPartFiniteAndFree
import Definitions.hex_76.hex_00.Def_Formalism_AdmissibleDesigns_PiEquiv2
import Definitions.hex_6a.hex_ad.Def_Formalism_AdmissibleDesigns_RowLatticeFiniteFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
set_option linter.style.haveILetI false
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions.N.KHf Module Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.FIN Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))

theorem Formalism.MainNotions.N.KRowA.rDuO_cont (hc : TruncatedSeriesCountingIdentities.FamilyContinuous i r) (x : D.nd.X i) : Continuous (rDuO D.nd i r x) := by sorry
