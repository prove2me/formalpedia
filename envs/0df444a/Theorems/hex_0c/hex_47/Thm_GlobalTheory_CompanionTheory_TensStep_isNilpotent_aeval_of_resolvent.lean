-- Prove2me | Theorems.hex_0c.hex_47.Thm_GlobalTheory_CompanionTheory_TensStep_isNilpotent_aeval_of_resolvent
-- name    : GlobalTheory.CompanionTheory.TensStep.isNilpotent_aeval_of_resolvent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:11:56.509394+00:00
-- url     : https://prove2.me/theorems/0c47d52c-c66b-597d-b737-631e090bdf0c
-- title:
--   Tens Step: is Nilpotent aeval of resolvent
-- statement:
--   The Tens Step construction uses the is Nilpotent aeval of resolvent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L40-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/JacquetTensorDecomposition.lean#L40-L95

import Mathlib
import Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_ca.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_HermitianCharacters_CharacteristicIdentity
import Definitions.hex_33.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetTensorDecomposition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensStep
open GlobalTheory.CompanionTheory.Inh.CharId Formalism.REAL CompanionTheory.RgExh
variable {B : Type*} [Ring B] [Algebra ℂ B]

theorem GlobalTheory.CompanionTheory.TensStep.isNilpotent_aeval_of_resolvent {p f : ℂ → B} (hp : IsPolyFun p) (hf : IsPolyFun f) (Y : B)
    (c : ℂ[X]) (h : ∀ u, p u * (algebraMap ℂ B u - Y) = f u)
    (hnil : ∀ u, IsNilpotent (f u - algebraMap ℂ B (c.eval u)))
    (hcomm : ∀ u v, Commute (f u) (f v)) (hY : ∀ u, Commute (f u) Y) :
    IsNilpotent (aeval Y c) := by sorry
