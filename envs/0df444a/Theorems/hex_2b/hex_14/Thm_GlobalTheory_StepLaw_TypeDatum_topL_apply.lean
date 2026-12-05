-- Prove2me | Theorems.hex_2b.hex_14.Thm_GlobalTheory_StepLaw_TypeDatum_topL_apply
-- name    : GlobalTheory.StepLaw.TypeDatum.topL_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:20:40.517485+00:00
-- url     : https://prove2.me/theorems/2b147df2-de17-500b-a888-7a4809fcbc22
-- title:
--   Type Datum: top L apply
-- statement:
--   The Type Datum construction uses the top L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L95-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePlacesLocalDatumBlockTriangularLaw.lean#L95-L99

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StepLaw GlobalTheory.StepLaw.TypeDatum
variable {κ : Type} [CommRing κ] {a b r t j : ℕ}

theorem GlobalTheory.StepLaw.TypeDatum.topL_apply (hab : a ≤ b) (y : Matrix (Fin b) (Fin a) κ) (p q : Fin a) :
    topL a y p q = y (Fin.castLE hab p) q := by sorry
