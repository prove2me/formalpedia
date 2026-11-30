-- Prove2me | Theorems.hex_1f.hex_4d.Thm_GlobalTheory_T_formallyUnramified_of_residue
-- name    : GlobalTheory.T.formallyUnramified_of_residue
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:24:13.902367+00:00
-- url     : https://prove2.me/theorems/1f4dc4ca-b231-4817-9085-dd4a78d74cb3
-- title:
--   T: formally Unramified of residue
-- statement:
--   The T construction uses the formally Unramified of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormallyUnramifiedOfResidueStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FormallyUnramifiedOfResidueStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ef.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedOfResidue
import Mathlib
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedOfResidueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formallyUnramified_of_residue : ∀ {A B R : Type} [CommRing A] [CommRing B] [IsLocalRing B] [CommRing R] [IsLocalRing R] (ι : A →+* B) (ψ : B →+* R), ψ.Finite → (maximalIdeal B).map ψ = maximalIdeal R → ((residue R).comp (ψ.comp ι)).FormallyUnramified → ψ.FormallyUnramified := by sorry
