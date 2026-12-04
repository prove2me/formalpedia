-- Prove2me | Theorems.hex_23.hex_95.Thm_GlobalTheory_AdelMatLat_exists_int_mulVec_mem
-- name    : GlobalTheory.AdelMatLat.exists_int_mulVec_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:31:38.884801+00:00
-- url     : https://prove2.me/theorems/2395fb6c-8490-5b87-a58e-9d600156db1d
-- title:
--   Adel Mat Lat: exists int mul Vec mem
-- statement:
--   The Adel Mat Lat construction uses the exists int mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStableAlmostAllPlacesLeft.lean#L37-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeStableAlmostAllPlacesLeft.lean#L37-L54

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeStableAlmostAllPlacesLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.AdelMatLat

theorem GlobalTheory.AdelMatLat.exists_int_mulVec_mem {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E))
    (hL : L.IsLattice E) (N : Matrix (Fin n) (Fin n) E) : ∃ D : ℤ, D ≠ 0 ∧ ∀ x ∈ L, D • (N *ᵥ x) ∈ L := by sorry
