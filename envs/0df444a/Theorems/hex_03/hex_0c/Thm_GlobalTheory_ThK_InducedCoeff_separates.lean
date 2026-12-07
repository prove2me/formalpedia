-- Prove2me | Theorems.hex_03.hex_0c.Thm_GlobalTheory_ThK_InducedCoeff_separates
-- name    : GlobalTheory.ThK.InducedCoeff.separates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:08.87739+00:00
-- url     : https://prove2.me/theorems/030c971a-9e8a-5292-af96-2a52461ee8b7
-- title:
--   Induced Coeff: separates
-- statement:
--   The Induced Coeff construction uses the separates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneOrthogonalBasisExtension.lean#L144-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPlaneOrthogonalBasisExtension.lean#L144-L175

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsParDec
import Definitions.hex_dc.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneWittDecompositionStatement
import Definitions.hex_28.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StoneWeierstrassFiniteRepStatement
import Definitions.hex_f2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatePointsSmoothFiniteSpanStatement
import Definitions.hex_6d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrbitMeasureStatement
import Definitions.hex_05.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneParabolicDecompositionStatement
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesAltBis
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConjMaxCompact
import Definitions.hex_43.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalBasisExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.InducedCoeff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
open GlobalTheory.Orb (archMat)

theorem GlobalTheory.ThK.InducedCoeff.separates (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) {K : Subgroup (GAd σ J)} (hK : IsCompact (K : Set (GAd σ J)))
    {x y : GAd σ J} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) : ∃ f ∈ biFin (goodAlg σ J) K, f x ≠ f y := by sorry
