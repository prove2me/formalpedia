-- Prove2me | Theorems.hex_32.hex_59.Thm_GlobalTheory_CompanionTheory_LocalParam_charPol_of_deg_ne
-- name    : GlobalTheory.CompanionTheory.LocalParam.charPol_of_deg_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:14:29.577813+00:00
-- url     : https://prove2.me/theorems/32595170-5612-5b3f-b807-ef87fdf748b0
-- title:
--   Local Param: char Pol of deg ne
-- statement:
--   The Local Param construction uses the char Pol of deg ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L187-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L187-L271

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.CompanionTheory.LocalParam.charPol_of_deg_ne {x : WD h} {n : ℕ} (b : WDRep h (Fin n → ℂ)) (hM : Main x (WD.mk b))
    {U : Subgroup ↥(Weil h)} (hU : LocalGlobalAboveLAlt.Sub U) (hc : ∀ g ∈ ⁅U, U⁆, Triv (WD.mk b) g)
    {g : ↥(Weil h)} (hg : g ∈ U) (hd : deg g ≠ 0) : x.charPol g = (WD.mk b).charPol g := by sorry
