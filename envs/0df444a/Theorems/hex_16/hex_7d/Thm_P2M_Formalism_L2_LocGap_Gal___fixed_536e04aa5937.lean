-- Prove2me | Theorems.hex_16.hex_7d.Thm_P2M_Formalism_L2_LocGap_Gal___fixed_536e04aa5937
-- name    : P2M_Formalism_L2_LocGap_Gal___fixed_536e04aa5937
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:56:21.039532+00:00
-- url     : https://prove2.me/theorems/167d6aa1-d2dc-49ea-a737-9fa766036831
-- title:
--   P2 M Formalism L2 Loc Gap Gal   fixed 536e04aa5937: P2 M Formalism L2 Loc Gap Gal   fixed 536e04aa5937
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal   fixed 536e04aa5937 construction uses the P2 M Formalism L2 Loc Gap Gal   fixed 536e04aa5937 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L74-L78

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

theorem P2M_Formalism_L2_LocGap_Gal___fixed_536e04aa5937 (K : FinExt l) (x : ↥(K0 K)) (h : σ K x = x) :
    ∃ a : ℚ_[l], algebraMap ℚ_[l] ↥(K0 K) a = x := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σ_fixed» := P2M_Formalism_L2_LocGap_Gal___fixed_536e04aa5937
