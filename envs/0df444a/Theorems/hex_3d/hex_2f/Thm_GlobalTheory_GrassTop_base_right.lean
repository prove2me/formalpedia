-- Prove2me | Theorems.hex_3d.hex_2f.Thm_GlobalTheory_GrassTop_base_right
-- name    : GlobalTheory.GrassTop.base_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:36:57.926555+00:00
-- url     : https://prove2.me/theorems/3d2febf5-c5ff-57d7-9758-81334ec42b56
-- title:
--   Grass Top: base right
-- statement:
--   The Grass Top construction uses the base right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L119-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L119-L128

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_16.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpan
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_72.hex_39.Thm_GlobalTheory_Specialise_Specializes_base_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTop

theorem GlobalTheory.GrassTop.base_right (p : ℕ) (h : MvPolynomial (Bool × ℕ) ℝ) :
    h ∈ (J p 0).restrictScalars ℝ ⊔ Submodule.span ℝ (basis p 0) := by sorry
