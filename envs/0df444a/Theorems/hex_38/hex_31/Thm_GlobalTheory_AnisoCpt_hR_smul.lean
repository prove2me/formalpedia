-- Prove2me | Theorems.hex_38.hex_31.Thm_GlobalTheory_AnisoCpt_hR_smul
-- name    : GlobalTheory.AnisoCpt.hR_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:53.679229+00:00
-- url     : https://prove2.me/theorems/38315521-a998-5b02-be01-d1ce4e41498b
-- title:
--   Aniso Cpt: h R smul
-- statement:
--   The Aniso Cpt construction uses the h R smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactSetUnitaryHermitianReal.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompactSetUnitaryHermitianReal.lean#L120-L123

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_1f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSetUnitaryHermitianReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.AnisoCpt
open Metric Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (K : Type) [Field K] [Algebra F K]

theorem GlobalTheory.AnisoCpt.hR_smul (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E) (c : K)
    (x : Fin M → K ⊗[F] E) : hR K σ J (c • x) (c • x) = (c * c) • hR K σ J x x := by sorry
