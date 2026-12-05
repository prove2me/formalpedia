-- Prove2me | Theorems.hex_1c.hex_40.Thm_GlobalTheory_LeviCut_GridScalarProof_proj_mem
-- name    : GlobalTheory.LeviCut.GridScalarProof.proj_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:45:58.578224+00:00
-- url     : https://prove2.me/theorems/1c400afa-41b5-506c-8ab4-914988599736
-- title:
--   Grid Scalar Proof: proj mem
-- statement:
--   The Grid Scalar Proof construction uses the proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectorGridScalarOfProjectorScalar.lean#L67-L71

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]

theorem GlobalTheory.LeviCut.GridScalarProof.proj_mem {M : Type} [AddCommGroup M] [Module ℚ M] {S : Submodule ℚ M} {P Q : Module.End ℚ M}
    (hP : ∀ U ∈ S, P U ∈ S) (hQ : ∀ U ∈ S, Q U ∈ S) (K j : ℕ) : ∀ U ∈ S, proj K j P Q U ∈ S := by sorry
