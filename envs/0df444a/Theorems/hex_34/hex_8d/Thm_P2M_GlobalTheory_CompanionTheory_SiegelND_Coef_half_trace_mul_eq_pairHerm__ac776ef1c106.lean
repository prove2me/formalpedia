-- Prove2me | Theorems.hex_34.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_SiegelND_Coef_half_trace_mul_eq_pairHerm__ac776ef1c106
-- name    : P2M_GlobalTheory_CompanionTheory_SiegelND_Coef_half_trace_mul_eq_pairHerm__ac776ef1c106
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:54:15.610183+00:00
-- url     : https://prove2.me/theorems/348d7331-ba38-5937-9fc0-edfa32ea0a6a
-- title:
--   P2 M Global Theory Companion Theory Siegel ND Coef half trace mul eq pair Herm  ac776ef1c106: P2 M Global Theory Companion Theory Siegel ND Coef half trace mul eq pair Herm  ac776ef1c106
-- statement:
--   The P2 M Global Theory Companion Theory Siegel ND Coef half trace mul eq pair Herm  ac776ef1c106 construction uses the P2 M Global Theory Companion Theory Siegel ND Coef half trace mul eq pair Herm  ac776ef1c106 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FubiniFourierHermitianIntegral.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FubiniFourierHermitianIntegral.lean#L55-L60

import Mathlib
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_14.hex_62.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountable
import Definitions.hex_f5.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GramNear
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FubiniFourierHermitianIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_SiegelND_Coef_half_trace_mul_eq_pairHerm__ac776ef1c106 (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {n : ℕ} (S G : HermR R σ n) :
    algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E)
      (Matrix.trace ((G : Matrix (Fin n) (Fin n) (R ⊗[F] E)) * (S : Matrix (Fin n) (Fin n) (R ⊗[F] E)))) =
    pairHerm R σ n S G := by sorry

alias «GlobalTheory».«CompanionTheory».«SiegelND».«Coef».«half_trace_mul_eq_pairHerm'» := P2M_GlobalTheory_CompanionTheory_SiegelND_Coef_half_trace_mul_eq_pairHerm__ac776ef1c106
