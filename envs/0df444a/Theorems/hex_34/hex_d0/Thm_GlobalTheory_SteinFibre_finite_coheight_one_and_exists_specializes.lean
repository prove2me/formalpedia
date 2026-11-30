-- Prove2me | Theorems.hex_34.hex_d0.Thm_GlobalTheory_SteinFibre_finite_coheight_one_and_exists_specializes
-- name    : GlobalTheory.SteinFibre.finite_coheight_one_and_exists_specializes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:16:01.459698+00:00
-- url     : https://prove2.me/theorems/34d0d8e3-210c-50cf-9af8-cdc26afada83
-- title:
--   Stein Fibre: finite coheight one and exists specializes
-- statement:
--   The Stein Fibre construction uses the finite coheight one and exists specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L44-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L44-L95

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_d7.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreOverMaximalCodimOneFinite
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre

theorem GlobalTheory.SteinFibre.finite_coheight_one_and_exists_specializes (X : Scheme.{0}) [IsIntegral X] [IsNoetherian X]
    [Ring.DimensionLEOne Γ(X, ⊤)] (P : Ideal Γ(X, ⊤)) (t : Γ(X, ⊤)) (hP : P.IsMaximal)
    (htP : t ∈ P) (ht : t ≠ 0) :
    {z : X | under z = P ∧ Order.coheight z = 1}.Finite ∧
      ∀ x : X, under x = P → ∃ z : X, under z = P ∧ Order.coheight z = 1 ∧ z ⤳ x := by sorry
