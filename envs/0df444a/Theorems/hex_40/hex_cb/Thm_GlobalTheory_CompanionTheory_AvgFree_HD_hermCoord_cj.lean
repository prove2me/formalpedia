-- Prove2me | Theorems.hex_40.hex_cb.Thm_GlobalTheory_CompanionTheory_AvgFree_HD_hermCoord_cj
-- name    : GlobalTheory.CompanionTheory.AvgFree.HD.hermCoord_cj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:54.094605+00:00
-- url     : https://prove2.me/theorems/40cb7002-e92f-5f52-85a2-2f3abf642290
-- title:
--   HD: herm Coord cj
-- statement:
--   The HD construction uses the herm Coord cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L215-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalScalingMeasureByUnit.lean#L215-L254

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_22.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_PseudoMetrizableAEf
import Definitions.hex_3d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalScalingMeasureByUnit
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.HD
open PI.IwaMeasEx.MH GlobalTheory.CompanionTheory.SW
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.AvgFree.HD.hermCoord_cj [TopologicalSpace R] [CharZero F] {σ : E →ₐ[F] E} (hinv : ∀ x, σ (σ x) = x)
    (h2 : Module.finrank F E = 2) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ) (s : (R ⊗[F] E)ˣ) (r : Rˣ)
    (hr : (s : R ⊗[F] E) * sigR R σ (s : R ⊗[F] E) = (r : R) ⊗ₜ[F] (1 : E)) {n : ℕ} (l : Fin n)
    (y z : HermR R σ n)
    (hz : (z : Matrix (Fin n) (Fin n) (R ⊗[F] E)) =
      cjM R σ (dMat R l (s : R ⊗[F] E)) (y : Matrix (Fin n) (Fin n) (R ⊗[F] E))) :
    HaarCoord.hermCoord R σ n z =
      ((fun i => ((uU l r i : Rˣ) : R) * (HaarCoord.hermCoord R σ n y).1 i),
       (fun p => ((cU l s (Units.map (sigR R σ : R ⊗[F] E →* R ⊗[F] E) s) p : (R ⊗[F] E)ˣ) : R ⊗[F] E) *
          (HaarCoord.hermCoord R σ n y).2 p)) := by sorry
