-- Prove2me | Theorems.hex_44.hex_5d.Thm_PositivityTheory_RgJS_NormExponentLemmas_val_eq
-- name    : PositivityTheory.RgJS.NormExponentLemmas.val_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T00:44:33.662115+00:00
-- url     : https://prove2.me/theorems/445d4b8d-b525-5714-9697-c7169d5362bd
-- title:
--   Norm Exponent Lemmas: val eq
-- statement:
--   The Norm Exponent Lemmas construction uses the val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/AbsoluteRigidity/DeterminantCharacterSplit/NormExponentEquality.lean#L59-L85

import Definitions.hex_d6.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_CauchyLoc
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_d9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalEqTwistNormalised
import Definitions.hex_e3.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_AbsoluteRigidity_DeterminantCharacterSplit_NormExponentEquality
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_c5.hex_06.Thm_GlobalTheory_Mem_Chr_HChar_val_eq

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

theorem PositivityTheory.RgJS.NormExponentLemmas.val_eq (τ : ℝ) (w : HeightOneSpectrum (𝓞 E)) :
    (((cpowChar E ((τ : ℂ) * Complex.I)).val w : ℂˣ) : ℂ) =
      (Ideal.absNorm w.asIdeal : ℂ) ^ (-((τ : ℂ) * Complex.I)) := by sorry
