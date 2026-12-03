-- Prove2me | Theorems.hex_04.hex_4e.Thm_Formalism_MainNotions_N_K_TB_length_le_semi
-- name    : Formalism.MainNotions.N.K.TB.length_le_semi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:46:19.297252+00:00
-- url     : https://prove2.me/theorems/044e99d9-ea74-566b-97f0-981ade1ab752
-- title:
--   TB: length le semi
-- statement:
--   The TB construction uses the length le semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TrivialBoundTargetOfDict.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TrivialBoundTargetOfDict.lean#L17-L41

import Definitions.hex_53.hex_0c.Def_Formalism_AdmissibleDesigns_RowTrivialBoundOfAdmitted
import Definitions.hex_63.hex_e4.Def_Formalism_AdmissibleDesigns_TrivialBoundTargetOfDict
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.TB
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.WeaklyAdmissibleFiltrations Formalism.NG Formalism.RepresentationBoundsCohomology.BR
variable {R S : Type} [CommRing R] [CommRing S] (σ : R ≃+* S)

theorem Formalism.MainNotions.N.K.TB.length_le_semi {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    (f : M →+ N) (hf : Function.Injective f) (hs : ∀ (a : R) (m : M), f (a • m) = σ a • f m) :
    Module.length R M ≤ Module.length S N := by sorry
