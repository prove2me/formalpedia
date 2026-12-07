-- Prove2me | Theorems.hex_3d.hex_86.Thm_GlobalTheory_IwaPlace_SdComap_exists_natCast_mul_mem_intAE
-- name    : GlobalTheory.IwaPlace.SdComap.exists_natCast_mul_mem_intAE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:13:38.804172+00:00
-- url     : https://prove2.me/theorems/3d8695db-3ebb-51ff-93af-76852235797d
-- title:
--   Sd Comap: exists nat Cast mul mem int AE
-- statement:
--   The Sd Comap construction uses the exists nat Cast mul mem int AE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L49-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L49-L72

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.SdComap
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem GlobalTheory.IwaPlace.SdComap.exists_natCast_mul_mem_intAE (z : Af D.host.F ⊗[D.host.F] D.host.E) :
    ∃ n : ℕ, 0 < n ∧ (n : Af D.host.F ⊗[D.host.F] D.host.E) * z ∈ intAE D := by sorry
