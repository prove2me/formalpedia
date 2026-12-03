-- Prove2me | Theorems.hex_00.hex_42.Thm_Formalism_MainNotions_N_K_TBa_jK_equiv
-- name    : Formalism.MainNotions.N.K.TBa.jK_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:54:45.576213+00:00
-- url     : https://prove2.me/theorems/004243b1-0072-559f-aced-658c9a112f2f
-- title:
--   TBa: j K equiv
-- statement:
--   The TBa construction uses the j K equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TwistedTargetOfInputs.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/TwistedTargetOfInputs.lean#L47-L55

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
variable {G : Type} [Group G] {LL : Type} [Field LL]
    {O : Type} [CommRing O] [IsDomain O] {e : FractionRing O ≃+* LL}
    {A T' GG : Type} [Ring A] [Algebra O A] [CommRing T'] [Algebra T' A] [Group GG]
    (r : GG →* A) (χ : GG →* T'ˣ) (E : A) (Dw : Subgroup GG) (eG : ↥Dw ≃* G)

theorem Formalism.MainNotions.N.K.TBa.jK_equiv (g : GG) (v : MK (O := O) (↥(Ymod r χ E) × O)) :
    jK r χ E (locRep (ytRep O r χ E) g v) = locRep (lRep O r χ) g (jK r χ E v) := by sorry
