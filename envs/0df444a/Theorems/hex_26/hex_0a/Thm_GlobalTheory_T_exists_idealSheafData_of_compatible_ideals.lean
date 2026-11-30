-- Prove2me | Theorems.hex_26.hex_0a.Thm_GlobalTheory_T_exists_idealSheafData_of_compatible_ideals
-- name    : GlobalTheory.T.exists_idealSheafData_of_compatible_ideals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:39:57.513932+00:00
-- url     : https://prove2.me/theorems/260ada42-c0b0-52a0-a207-0215f15162d3
-- title:
--   T: exists ideal Sheaf Data of compatible ideals
-- statement:
--   The T construction uses the exists ideal Sheaf Data of compatible ideals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDataOfCompatibleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIdealSheafDataOfCompatibleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatible
import Mathlib
import Definitions.hex_cf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSheafDataOfCompatibleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_idealSheafData_of_compatible_ideals : ∀ {X : Scheme.{0}} (𝒜 : Set X.affineOpens), (∀ W ∈ 𝒜, ∀ W' : X.affineOpens, W' ≤ W → W' ∈ 𝒜) → (∀ x : X, ∃ W ∈ 𝒜, x ∈ W.1) → ∀ (k : ∀ W : X.affineOpens, Ideal Γ(X, W)), (∀ W ∈ 𝒜, ∀ (W' : X.affineOpens) (h : W' ≤ W), (k W).map (X.presheaf.map (homOfLE h).op).hom = k W') → ∃ I : X.IdealSheafData, ∀ W ∈ 𝒜, I.ideal W = k W := by sorry
