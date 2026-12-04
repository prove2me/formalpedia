-- Prove2me | Theorems.hex_32.hex_3f.Thm_P2M_GlobalTheory_FunObj_Comparison__lowZero_r_9daae4770eeb
-- name    : P2M_GlobalTheory_FunObj_Comparison__lowZero_r_9daae4770eeb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:31:24.844625+00:00
-- url     : https://prove2.me/theorems/323f63db-5fad-51f3-9204-a0c668e99eb3
-- title:
--   P2 M Global Theory Fun Obj Comparison  low Zero r 9daae4770eeb: P2 M Global Theory Fun Obj Comparison  low Zero r 9daae4770eeb
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  low Zero r 9daae4770eeb construction uses the P2 M Global Theory Fun Obj Comparison  low Zero r 9daae4770eeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L317-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L317-L324

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {S κ K : Type} [CommRing S] [CommRing κ] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {φ : S →+* κ} {ψ : S →+* K}
variable {r t : ℕ}
variable {j j' a b : ℕ} {ea : Ix (Fin r) (Fin t) j ≃ Fin a} {eb : Ix (Fin r) (Fin t) j' ≃ Fin b}
omit [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem P2M_GlobalTheory_FunObj_Comparison__lowZero_r_9daae4770eeb (h : IsRed φ ψ) (ha : IsIx ea) (hb : IsIx eb) (N : Matrix (Fin b) (Fin a) S) :
    LowZero r (N.map φ) ↔ MaxM ((N.map ψ).submatrix eb ea).toBlocks₂₁ := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«lowZero_r» := P2M_GlobalTheory_FunObj_Comparison__lowZero_r_9daae4770eeb
