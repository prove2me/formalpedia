-- Prove2me | Theorems.hex_1f.hex_65.Thm_GlobalTheory_FourCopiesIso_linearIndependent_of_orthogonal
-- name    : GlobalTheory.FourCopiesIso.linearIndependent_of_orthogonal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:33:09.453433+00:00
-- url     : https://prove2.me/theorems/1f65b5c8-163d-5d03-83db-a1bc26de4fe7
-- title:
--   Four Copies Iso: linear Independent of orthogonal
-- statement:
--   The Four Copies Iso construction uses the linear Independent of orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyIsoKG.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyIsoKG.lean#L9-L21

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_3d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImaginaryQuadraticFieldStructure
import Definitions.hex_ff.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyIsoKG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker Matrix
open scoped BigOperators
open GlobalTheory GlobalTheory.FourCopiesIso

theorem GlobalTheory.FourCopiesIso.linearIndependent_of_orthogonal {K V J : Type} [Field K] [AddCommGroup V] [Module K V]
    (h : V → V →ₗ[K] K) (v : J → V) (h0 : ∀ i, h (v i) (v i) ≠ 0) (ho : ∀ i j, i ≠ j → h (v j) (v i) = 0) :
    LinearIndependent K v := by sorry
