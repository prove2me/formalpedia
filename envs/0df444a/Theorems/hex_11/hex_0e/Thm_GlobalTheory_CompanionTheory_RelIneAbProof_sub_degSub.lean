-- Prove2me | Theorems.hex_11.hex_0e.Thm_GlobalTheory_CompanionTheory_RelIneAbProof_sub_degSub
-- name    : GlobalTheory.CompanionTheory.RelIneAbProof.sub_degSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:06:02.911998+00:00
-- url     : https://prove2.me/theorems/110eccb3-dc0b-5b0b-8a8c-8d8a88c566c2
-- title:
--   Rel Ine Ab Proof: sub deg Sub
-- statement:
--   The Rel Ine Ab Proof construction uses the sub deg Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationInequalityAbelian.lean#L72-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationInequalityAbelian.lean#L72-L87

import Mathlib
import Definitions.hex_d9.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransfer
import Definitions.hex_ec.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationInequalityAbelian
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.CompanionTheory.RelIneAbProof.sub_degSub {f : ℕ} (hf : 0 < f) : LocalGlobalAboveLAlt.Sub (degSub h f) := by sorry
