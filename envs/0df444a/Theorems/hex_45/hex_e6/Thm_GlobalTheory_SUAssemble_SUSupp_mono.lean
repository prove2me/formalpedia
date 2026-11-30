-- Prove2me | Theorems.hex_45.hex_e6.Thm_GlobalTheory_SUAssemble_SUSupp_mono
-- name    : GlobalTheory.SUAssemble.SUSupp_mono
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:59:56.617445+00:00
-- url     : https://prove2.me/theorems/45e66880-26f4-50a6-b236-dd03d0c11b15
-- title:
--   SUAssemble: SUSupp mono
-- statement:
--   The SUAssemble construction uses the SUSupp mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncMemSUAdelic.lean#L141-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TruncMemSUAdelic.lean#L141-L144

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMemSUAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open GlobalTheory GlobalTheory.SUAssemble
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E)

theorem GlobalTheory.SUAssemble.SUSupp_mono {ε ε' : AF F} (hε : ε * ε' = ε') {g : HA (AF F) σ J} (hg : g ∈ SUSupp σ J ε') :
    g ∈ SUSupp σ J ε := by sorry
