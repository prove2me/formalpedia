-- Prove2me | Theorems.hex_0c.hex_17.Thm_Formalism_MainNotions_N_K_card_first_block
-- name    : Formalism.MainNotions.N.K.card_first_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:38:07.844148+00:00
-- url     : https://prove2.me/theorems/0c17ff3c-3975-506d-8dac-2fc12714b05f
-- title:
--   K: card first block
-- statement:
--   The K construction uses the card first block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L350-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L350-L351

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions Formalism.MainNotions.N
variable {D : D7} (i : D.nd.Loc) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i)
open Formalism.MainNotions.N.Glob Formalism.BasicNotions.Loc

theorem Formalism.MainNotions.N.K.card_first_block : Fintype.card {a // RepresentationBoundsCohomology.blk D.R a = 0} = D.R.r := by sorry
