-- Prove2me | Theorems.hex_00.hex_15.Thm_GlobalTheory_CompanionTheory_RelIneAbProof_exists_commute
-- name    : GlobalTheory.CompanionTheory.RelIneAbProof.exists_commute
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:05:07.677627+00:00
-- url     : https://prove2.me/theorems/00152b71-7c06-51fb-88f7-cf999cedc2ce
-- title:
--   Rel Ine Ab Proof: exists commute
-- statement:
--   The Rel Ine Ab Proof construction uses the exists commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationInequalityAbelian.lean#L29-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationInequalityAbelian.lean#L29-L59

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ec.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open scoped commutatorElement
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelIneAbProof
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.CompanionTheory.RelIneAbProof.exists_commute {Γ : Type*} [Group Γ] (R : ↥(Weil h) →* Γ) (hR : IsSmooth R)
    (φ : ↥(Weil h)) :
    ∃ f : ℕ, 0 < f ∧ ∀ i : ↥(Ine (F := E) A), Commute (R φ ^ f) (R (ineIncl h i)) := by sorry
