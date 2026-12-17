-- Prove2me | Theorems.hex_32.hex_03.Thm_P2M_GlobalTheory_BotUnitMove_frame_cancel__2ae76e75f474
-- name    : P2M_GlobalTheory_BotUnitMove_frame_cancel__2ae76e75f474
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:03:21.960213+00:00
-- url     : https://prove2.me/theorems/32037e1c-1d00-5307-969b-578e6e2dfeb4
-- title:
--   P2 M Global Theory Bot Unit Move frame cancel  2ae76e75f474: P2 M Global Theory Bot Unit Move frame cancel  2ae76e75f474
-- statement:
--   The P2 M Global Theory Bot Unit Move frame cancel  2ae76e75f474 construction uses the P2 M Global Theory Bot Unit Move frame cancel  2ae76e75f474 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedUnitariesMovingBottomTriples.lean#L184-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSupportedUnitariesMovingBottomTriples.lean#L184-L189

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdLatEq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdeles
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotent
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLiftIdempotentFormStatement
import Definitions.hex_89.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFinitePartIdempotentBlendMemLatticeStabilStatement
import Definitions.hex_c5.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedUnitariesMovingBottomTriples
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.BotUnitMove
variable {D : D7}

theorem P2M_GlobalTheory_BotUnitMove_frame_cancel__2ae76e75f474 {R : Type} [CommRing R] {m n : ℕ} (a₀ a₁ : GL (Fin m) R) (b₀ b₁ : GL (Fin n) R)
    (x : Matrix (Fin n) (Fin m) R) :
    HMul.hMul (HMul.hMul (b₁⁻¹).val (HMul.hMul (b₁ * b₀⁻¹).val (HMul.hMul x (a₀ * a₁⁻¹).val))) a₁.val =
      HMul.hMul (HMul.hMul (b₀⁻¹).val x) a₀.val := by sorry

alias «GlobalTheory».«BotUnitMove».«frame_cancel'» := P2M_GlobalTheory_BotUnitMove_frame_cancel__2ae76e75f474
