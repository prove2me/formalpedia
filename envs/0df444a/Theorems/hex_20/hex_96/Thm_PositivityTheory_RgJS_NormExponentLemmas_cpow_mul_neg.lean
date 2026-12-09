-- Prove2me | Theorems.hex_20.hex_96.Thm_PositivityTheory_RgJS_NormExponentLemmas_cpow_mul_neg
-- name    : PositivityTheory.RgJS.NormExponentLemmas.cpow_mul_neg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:43:29.391071+00:00
-- url     : https://prove2.me/theorems/2096e168-4027-5f31-a02d-473f0480858c
-- title:
--   Norm Exponent Lemmas: cpow mul neg
-- statement:
--   The Norm Exponent Lemmas construction uses the cpow mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L18-L29

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_d9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalised
import Definitions.hex_e3.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantCharacterSplit_NormExponentEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.DiscSpec GlobalTheory.UnitaryBC
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.UnitaryHeckeChar GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.IdeleCovolume GlobalTheory.CuspRep.Central
open PositivityTheory PositivityTheory.RgJS PositivityTheory.RgJS.NormExponentLemmas
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem PositivityTheory.RgJS.NormExponentLemmas.cpow_mul_neg (τ : ℝ) :
    cpowChar E ((τ : ℂ) * Complex.I) * cpowChar E (((-τ : ℝ) : ℂ) * Complex.I) = 1 := by sorry
