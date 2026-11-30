-- Prove2me | Theorems.hex_04.hex_b2.Thm_Formalism_L2_LocGap_Gal_eq_FrobQ_of_congr
-- name    : Formalism.L2.LocGap.Gal.eq_FrobQ_of_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:51:15.030323+00:00
-- url     : https://prove2.me/theorems/04b20aef-473f-5aff-ae3f-37d94d970007
-- title:
--   Gal: eq Frob Q of congr
-- statement:
--   The Gal construction uses the eq Frob Q of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L151-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/FiniteDimensionalQ0.lean#L151-L159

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
variable {F : IntermediateField ℚ_[l] (Om l)}

theorem Formalism.L2.LocGap.Gal.eq_FrobQ_of_congr (hF : FiniteDimensional ℚ_[l] F) (hle : F ≤ MaximalUnramifiedExtension l) (g : GQ l)
    (hg : ∀ x ∈ F, ‖x‖ ≤ 1 → ‖g x - x ^ l‖ < 1) {x : Om l} (hx : x ∈ F) : g x = FrobQ l x := by sorry
