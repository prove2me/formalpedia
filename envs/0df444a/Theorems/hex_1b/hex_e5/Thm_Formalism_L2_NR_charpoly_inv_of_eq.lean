-- Prove2me | Theorems.hex_1b.hex_e5.Thm_Formalism_L2_NR_charpoly_inv_of_eq
-- name    : Formalism.L2.NR.charpoly_inv_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:20.128917+00:00
-- url     : https://prove2.me/theorems/1be5a832-a134-544c-84ca-f5e539bd3ee8
-- title:
--   NR: charpoly inv of eq
-- statement:
--   The NR construction uses the charpoly inv of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L89-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/ValLeOneOfIsIntegral.lean#L89-L128

import Definitions.hex_e8.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RhoDefs
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_d5.hex_87.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ValLeOneOfIsIntegral
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual NumberField IsDedekindDomain Polynomial
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.NR
variable {K : Type} [Field K]

theorem Formalism.L2.NR.charpoly_inv_of_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (hM : IsUnit M) (s : Multiset K)
    (hs : M.charpoly = (s.map fun μ => X - C μ).prod) :
    (M⁻¹).charpoly = (s.map fun μ => X - C μ⁻¹).prod := by sorry
