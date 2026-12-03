-- Prove2me | Theorems.hex_18.hex_3b.Thm_Formalism_MainNotions_N_K_incl_smul
-- name    : Formalism.MainNotions.N.K.incl_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:36:12.14216+00:00
-- url     : https://prove2.me/theorems/183b581e-086f-5bca-9c10-6a467aaaf060
-- title:
--   K: incl smul
-- statement:
--   The K construction uses the incl smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L147-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/RankReductionIdempotentOne.lean#L147-L147

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
variable (O : Type) [CommRing O] {A : Type} [Ring A] [Algebra O A] (x : A)

theorem Formalism.MainNotions.N.K.incl_smul (a : A) (p : LeftId O x) : incl O x (a • p) = a * incl O x p := by sorry
