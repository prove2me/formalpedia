-- Prove2me | Theorems.hex_03.hex_f6.Thm_GlobalTheory_PtSel_selCore
-- name    : GlobalTheory.PtSel.selCore
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:00:26.480888+00:00
-- url     : https://prove2.me/theorems/03f60008-fd05-55e7-a626-4e8aaaf95d8f
-- title:
--   Pt Sel: sel Core
-- statement:
--   The Pt Sel construction uses the sel Core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameCharEqOne.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SameCharEqOne.lean#L66-L74

import Mathlib
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRhoConjLatTpsi
import Definitions.hex_67.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SPiTopEqSTLoc
import Definitions.hex_11.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalHomOfNatCast
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NlenLeLenN
import Definitions.hex_07.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameCharEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.PtCore
open GlobalTheory GlobalTheory.PtSel

theorem GlobalTheory.PtSel.selCore : GlobalTheory.TwSys.Cheb → ∀ (D : D7) (C : NChoice D), NChTie D C → TriplesGood D → GoodPtRow D →
    ResAbsIrr D → SameTwist D C →
    ∀ ρ : ∀ i : D.nd.Loc, D.nd.X i → (Formalism.MainNotions.N.GE D.nd →* GL (Fin D.R.r) (D.nd.O i)),
      (∀ i, ∀ π ∈ D.nd.Zgood i, GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions.IsRhoPt D i π (ρ i π)) → SelCore D C ρ := by sorry
