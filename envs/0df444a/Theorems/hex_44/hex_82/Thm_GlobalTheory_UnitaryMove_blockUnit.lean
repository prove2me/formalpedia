-- Prove2me | Theorems.hex_44.hex_82.Thm_GlobalTheory_UnitaryMove_blockUnit
-- name    : GlobalTheory.UnitaryMove.blockUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:22:55.766303+00:00
-- url     : https://prove2.me/theorems/4482a159-3fa6-52c1-839a-159c59f1fa3d
-- title:
--   Unitary Move: block Unit
-- statement:
--   The Unitary Move construction uses the block Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLiftIdempotentForm.lean#L43-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaLiftIdempotentForm.lean#L43-L74

import Mathlib
import Definitions.hex_07.hex_76.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MemHalfCosetSelf
import Definitions.hex_32.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdLatEq
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdeles
import Definitions.hex_86.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalisationEqStdAtOfCongruentOneAtPrime
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteAdeleCMMemIntegralOfIdempotent
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_fe.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaLiftIdempotentForm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.UnitaryMove
variable {A : Type} [CommRing A] {n : ℕ} (c : A →+* A)

theorem GlobalTheory.UnitaryMove.blockUnit (hc : ∀ a, c (c a) = a) {e : A} (he : e * e = e) (he' : e * c e = 0)
    (P Q : Matrix (Fin n) (Fin n) A) (hPQ : e • (P * Q) = e • (1 : Matrix (Fin n) (Fin n) A))
    (hQP : e • (Q * P) = e • (1 : Matrix (Fin n) (Fin n) A)) :
    ((1 - e - c e) • (1 : Matrix (Fin n) (Fin n) A) + e • P + c e • ct c Q) *
        ((1 - e - c e) • (1 : Matrix (Fin n) (Fin n) A) + e • Q + c e • ct c P) = 1 ∧
      ((1 - e - c e) • (1 : Matrix (Fin n) (Fin n) A) + e • Q + c e • ct c P) *
        ((1 - e - c e) • (1 : Matrix (Fin n) (Fin n) A) + e • P + c e • ct c Q) = 1 ∧
      ct c ((1 - e - c e) • (1 : Matrix (Fin n) (Fin n) A) + e • P + c e • ct c Q) =
        (1 - e - c e) • (1 : Matrix (Fin n) (Fin n) A) + e • Q + c e • ct c P := by sorry
