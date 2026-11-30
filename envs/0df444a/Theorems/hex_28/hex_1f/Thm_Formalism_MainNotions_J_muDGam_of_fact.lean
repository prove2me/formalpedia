-- Prove2me | Theorems.hex_28.hex_1f.Thm_Formalism_MainNotions_J_muDGam_of_fact
-- name    : Formalism.MainNotions.J.muDGam_of_fact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:06:41.858252+00:00
-- url     : https://prove2.me/theorems/281fb89c-f7c7-5091-b667-4c0e89b194a1
-- title:
--   J: mu DGam of fact
-- statement:
--   The J construction uses the mu DGam of fact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L756-L765
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SumLogPrimeFactorsLe.lean#L756-L765

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Pointwise
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.HN
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.MainNotions.J.muDGam_of_fact {eps : ℝ} (Fm : FamP eps)
    (h : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, FactDGam (Fm.D x i) C) : MuDGam Fm := by sorry
