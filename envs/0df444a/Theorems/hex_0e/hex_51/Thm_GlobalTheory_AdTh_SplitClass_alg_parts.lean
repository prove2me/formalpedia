-- Prove2me | Theorems.hex_0e.hex_51.Thm_GlobalTheory_AdTh_SplitClass_alg_parts
-- name    : GlobalTheory.AdTh.SplitClass.alg_parts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:08.600738+00:00
-- url     : https://prove2.me/theorems/0e51d2bf-dd00-5ccc-a27c-74bab3bfe79a
-- title:
--   Split Class: alg parts
-- statement:
--   The Split Class construction uses the alg parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationSplitSupportProjectsVacuum.lean#L209-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepresentationSplitSupportProjectsVacuum.lean#L209-L242

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_27.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassicallyStatement
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicVacuumReadsMultipleClassicalVacuumStatement
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_b4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_6f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationSplitSupportProjectsVacuum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.AdLat Formalism.IndefR
variable {D : D7}

theorem GlobalTheory.AdTh.SplitClass.alg_parts {R : Type} [CommRing R] {n : ℕ} {a c a' c' : R} (h1 : a * a = a) (h2 : c * c = c) (h3 : a * c = 0)
    (h4 : a' * a' = a') (h5 : c' * c' = c') (h6 : a' * c' = 0) (h7 : a * a' = 0) (h8 : c * c' = 0) (h9 : a * c' = 0)
    (h10 : c * a' = 0) {M M₀ M' : Matrix (Fin n) (Fin n) R} (hM : (a + a' + (c + c')) • (M - 1) = M - 1)
    (h₀ : M₀ = (a + c) • M + (1 - (a + c)) • 1) (h' : M' = (1 - (a + c)) • M + (1 - (1 - (a + c))) • 1) :
    M = M₀ * M' ∧ (a + c) • (M₀ - 1) = M₀ - 1 ∧ (a' + c') • (M' - 1) = M' - 1 ∧
      (a + a') * M.det + (1 - (a + a')) = (a * M₀.det + (1 - a)) * (a' * M'.det + (1 - a')) ∧
      (a + c) • M' = (a + c) • 1 ∧ (1 - (a + c)) • M' = (1 - (a + c)) • M := by sorry
