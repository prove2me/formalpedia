-- Prove2me | Theorems.hex_48.hex_3a.Thm_P2M_Formalism_L2_LocGap_Gal__E_pow_coe_48c1f211f1e4
-- name    : P2M_Formalism_L2_LocGap_Gal__E_pow_coe_48c1f211f1e4
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:53:03.889308+00:00
-- url     : https://prove2.me/theorems/483aa464-d1ae-4bea-aed7-f84e89925ec5
-- title:
--   P2 M Formalism L2 Loc Gap Gal  E pow coe 48c1f211f1e4: P2 M Formalism L2 Loc Gap Gal  E pow coe 48c1f211f1e4
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal  E pow coe 48c1f211f1e4 construction uses the P2 M Formalism L2 Loc Gap Gal  E pow coe 48c1f211f1e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalUnramifiedSubfield.lean#L34-L39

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

theorem P2M_Formalism_L2_LocGap_Gal__E_pow_coe_48c1f211f1e4 (K : FinExt l) (i : ℕ) (x : ↥(K0 K)) :
    (((σE K ^ i) x : ↥(K0 K)) : Om l) = (FrobQ l ^ i) (x : Om l) := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«σE_pow_coe» := P2M_Formalism_L2_LocGap_Gal__E_pow_coe_48c1f211f1e4
