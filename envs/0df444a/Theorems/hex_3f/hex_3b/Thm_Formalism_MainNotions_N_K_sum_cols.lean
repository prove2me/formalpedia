-- Prove2me | Theorems.hex_3f.hex_3b.Thm_Formalism_MainNotions_N_K_sum_cols
-- name    : Formalism.MainNotions.N.K.sum_cols
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:38:01.232302+00:00
-- url     : https://prove2.me/theorems/3f3b542d-7568-5d5c-af55-9bca15b81386
-- title:
--   K: sum cols
-- statement:
--   The K construction uses the sum cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L265-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/HigherColumnInvariantsBound.lean#L265-L270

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

theorem Formalism.MainNotions.N.K.sum_cols {β : Type} [AddCommMonoid β] (f : ℕ → β) :
    ∑ n ∈ Finset.univ.image (colIdx i dc), f n = ∑ v ∈ dc.col, f (idx i dc v) := by sorry
