-- Prove2me | Theorems.hex_0f.hex_67.Thm_GlobalTheory_LatticeLocal_idem_inr_mul
-- name    : GlobalTheory.LatticeLocal.idem_inr_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:31:13.865887+00:00
-- url     : https://prove2.me/theorems/0f673f06-94c7-5a52-925e-623d6430a3b2
-- title:
--   Lattice Local: idem inr mul
-- statement:
--   The Lattice Local construction uses the idem inr mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilMatrixComponentAtPlaceMemCompletedLattice.lean#L43-L48

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatticeLocal
variable {D : D7}

theorem GlobalTheory.LatticeLocal.idem_inr_mul (τ : D.what₂.Tau) (α : Af D.host.F) (m : D.host.E) :
    idem D (.inr τ) * (pairA D.host.F 0 α ⊗ₜ[D.host.F] m) = 0 := by sorry
