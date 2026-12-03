-- Prove2me | Theorems.hex_46.hex_cf.Thm_Formalism_MainNotions_N_K_TBa_fixK
-- name    : Formalism.MainNotions.N.K.TBa.fixK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:54:46.314165+00:00
-- url     : https://prove2.me/theorems/46cf9d0a-30fb-5e13-9c97-9bd9f6bcf308
-- title:
--   TBa: fix K
-- statement:
--   The TBa construction uses the fix K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TwistedTargetOfInputs.lean#L214-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TwistedTargetOfInputs.lean#L214-L243

import Definitions.hex_ce.hex_71.Def_Formalism_AdmissibleDesigns_YtTargetOf
import Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
import Definitions.hex_89.hex_e8.Def_Formalism_AdmissibleDesigns_TwistedTargetOfInputs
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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TBa
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
open Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.K.TB Formalism.MainNotions.N.KHf
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)

theorem Formalism.MainNotions.N.K.TBa.fixK (hD : TruncatedSeriesCountingIdentities.SemisimpleDecomposition i r ρ π) :
    ∃ u₀ : Fin D.R.nV → KK D.nd i, u₀ ≠ 0 ∧ ∀ h : GE D.nd, (mapM (toK D.nd i) (rTwO D.nd i r π) h).mulVec u₀ = u₀ := by sorry
