-- Prove2me | Theorems.hex_35.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_KK_A_eq
-- name    : PositivityTheory.SiegelWeilFormula.KK.A_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:14:30.459843+00:00
-- url     : https://prove2.me/theorems/35ef15da-adcc-5e97-9d37-50d3193d1fa6
-- title:
--   KK: A eq
-- statement:
--   The KK construction uses the A eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/FrameBlockPairingSign.lean#L71-L88

import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open Matrix
variable {m n : ℕ}

theorem PositivityTheory.SiegelWeilFormula.KK.A_eq {A fr fi : Matrix (Fin m) (Fin m) ℂ} {sg : ℤˣ} {ζ : ℂ} (hfi' : fr * fi = 1) (hz : star ζ * ζ = 1)
    (hfr : ζ • (frᵀ * A * fr.map star) = ((sg : ℤ) : ℂ) • 1) :
    A = (((sg : ℤ) : ℂ) * star ζ) • (fiᵀ * fi.map star) := by sorry
