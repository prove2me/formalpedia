-- Prove2me | Theorems.hex_26.hex_b3.Thm_GlobalTheory_IwaPlace_SdComap_smul_mulVec_apply
-- name    : GlobalTheory.IwaPlace.SdComap.smul_mulVec_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:12:50.575687+00:00
-- url     : https://prove2.me/theorems/26b3a967-7c96-5d7f-9a83-d09ca620adc0
-- title:
--   Sd Comap: smul mul Vec apply
-- statement:
--   The Sd Comap construction uses the smul mul Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L123-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L123-L126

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

theorem GlobalTheory.IwaPlace.SdComap.smul_mulVec_apply {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R) (c : R)
    (i : Fin n) : (c • (M *ᵥ y)) i = c * y i + ∑ j, (c * (M i j - (1 : Matrix (Fin n) (Fin n) R) i j)) * y j := by sorry
