-- Prove2me | Theorems.hex_0a.hex_43.Thm_Formalism_L2_LocGap_Gal_FrobQ_pow_apply
-- name    : Formalism.L2.LocGap.Gal.FrobQ_pow_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:53:52.795867+00:00
-- url     : https://prove2.me/theorems/0a43a4af-1940-5ede-b34f-6796117e4d14
-- title:
--   Gal: Frob Q pow apply
-- statement:
--   The Gal construction uses the Frob Q pow apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L83-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L83-L86

import Mathlib
import Definitions.hex_8c.hex_91.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormLeOneIffIsIntegral
import Definitions.hex_34.hex_e6.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_ExistsDvdQKPowSubOne
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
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

theorem Formalism.L2.LocGap.Gal.FrobQ_pow_apply (i : ℕ) (x : Om l) : (FrobQ l ^ i) x = (LocalClassField.frobK l (Q0 l) ^ i) x := by sorry
