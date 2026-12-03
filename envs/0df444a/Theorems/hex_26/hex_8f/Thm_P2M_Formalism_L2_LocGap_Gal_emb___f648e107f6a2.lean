-- Prove2me | Theorems.hex_26.hex_8f.Thm_P2M_Formalism_L2_LocGap_Gal_emb___f648e107f6a2
-- name    : P2M_Formalism_L2_LocGap_Gal_emb___f648e107f6a2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:20.342559+00:00
-- url     : https://prove2.me/theorems/268f1542-78c7-4bc0-9089-f166de17beec
-- title:
--   P2 M Formalism L2 Loc Gap Gal emb   f648e107f6a2: P2 M Formalism L2 Loc Gap Gal emb   f648e107f6a2
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal emb   f648e107f6a2 construction uses the P2 M Formalism L2 Loc Gap Gal emb   f648e107f6a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L107-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L107-L118

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal_emb___f648e107f6a2 {K LL : FinExt l} (hle : K0 K ≤ LL.1) (τ : ↥(K0 K) →ₐ[ℚ_[l]] ↥(K0 K)) (hτ : τ = σ K)
    (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) : (emb hle (i + 1)).comp τ = emb hle i := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«emb_σ» := P2M_Formalism_L2_LocGap_Gal_emb___f648e107f6a2
