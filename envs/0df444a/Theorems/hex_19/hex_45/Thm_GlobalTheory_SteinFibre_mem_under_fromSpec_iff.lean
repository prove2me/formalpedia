-- Prove2me | Theorems.hex_19.hex_45.Thm_GlobalTheory_SteinFibre_mem_under_fromSpec_iff
-- name    : GlobalTheory.SteinFibre.mem_under_fromSpec_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:11:04.660059+00:00
-- url     : https://prove2.me/theorems/1945338c-b21b-5178-a5a2-4f171f080d34
-- title:
--   Stein Fibre: mem under from Spec iff
-- statement:
--   The Stein Fibre construction uses the mem under from Spec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreOverMaximalCodimOneFinite.lean#L10-L23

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

theorem GlobalTheory.SteinFibre.mem_under_fromSpec_iff {X : Scheme.{0}} {W : X.Opens} (hW : IsAffineOpen W)
    (y : Spec Γ(X, W)) (hy : hW.fromSpec y ∈ W) (t : Γ(X, ⊤)) :
    t ∈ under (hW.fromSpec y) ↔ X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t ∈ y.asIdeal := by sorry
