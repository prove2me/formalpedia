-- Prove2me | Theorems.hex_12.hex_0a.Thm_GlobalTheory_ZM_FormsFamily_map_vanIdeal_of_const_away
-- name    : GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_const_away
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:30:54.854605+00:00
-- url     : https://prove2.me/theorems/120aec88-f43e-54a2-8ca7-0140d02cce33
-- title:
--   Forms Family: map van Ideal of const away
-- statement:
--   The Forms Family construction uses the map van Ideal of const away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L283-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L283-L298

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.map_vanIdeal_of_const_away [IsReduced R] [Finite σ] [Finite Hh] (d : ℕ) (p : Hh → σ → R) (ρ : ℚ) (f : R)
    (h : ∀ (K : Type) [Field K] (x : R →+* K), x f ≠ 0 → (dimDeg (vanIdeal d fun h i => x (p h i)) d : ℚ) = ρ)
    (K : Type) [Field K] (x : R →+* K) (hx : x f ≠ 0) :
    (vanIdeal d p).map (map x) = vanIdeal d fun h i => x (p h i) := by sorry
