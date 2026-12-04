-- Prove2me | Theorems.hex_08.hex_23.Thm_P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_unitary__a84e15b4167b
-- name    : P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_unitary__a84e15b4167b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:28:27.484925+00:00
-- url     : https://prove2.me/theorems/0823e24e-853e-50c7-91fa-c447f7208ecd
-- title:
--   P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix unitary  a84e15b4167b: P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix unitary  a84e15b4167b
-- statement:
--   The P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix unitary  a84e15b4167b construction uses the P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix unitary  a84e15b4167b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L580-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L580-L582

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_unitary__a84e15b4167b (p : stabilizer₂ R σ J) :
    cT (sigR R σ) (matP R σ J p) * hypOne (JR R J) * matP R σ J p = hypOne (JR R J) := by sorry

alias «GlobalTheory».«CompanionTheory».«WeilSiegel».«HypStep».«Unf».«Struct».«toMatrix_unitary₂» := P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_unitary__a84e15b4167b
