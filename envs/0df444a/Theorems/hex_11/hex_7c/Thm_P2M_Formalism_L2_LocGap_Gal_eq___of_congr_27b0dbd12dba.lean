-- Prove2me | Theorems.hex_11.hex_7c.Thm_P2M_Formalism_L2_LocGap_Gal_eq___of_congr_27b0dbd12dba
-- name    : P2M_Formalism_L2_LocGap_Gal_eq___of_congr_27b0dbd12dba
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:56:19.595076+00:00
-- url     : https://prove2.me/theorems/117c4391-baaf-4836-9063-ba32e4cc6537
-- title:
--   P2 M Formalism L2 Loc Gap Gal eq   of congr 27b0dbd12dba: P2 M Formalism L2 Loc Gap Gal eq   of congr 27b0dbd12dba
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal eq   of congr 27b0dbd12dba construction uses the P2 M Formalism L2 Loc Gap Gal eq   of congr 27b0dbd12dba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L80-L92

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

theorem P2M_Formalism_L2_LocGap_Gal_eq___of_congr_27b0dbd12dba (K : FinExt l) (τ : ↥(K0 K) →ₐ[ℚ_[l]] ↥(K0 K))
    (hτ : ∀ x : ↥(K0 K), ‖((x : ↥(K0 K)) : Om l)‖ ≤ 1 →
      ‖(((τ x : ↥(K0 K))) : Om l) - ((x : ↥(K0 K)) : Om l) ^ l‖ < 1) : τ = σ K := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«eq_σ_of_congr» := P2M_Formalism_L2_LocGap_Gal_eq___of_congr_27b0dbd12dba
