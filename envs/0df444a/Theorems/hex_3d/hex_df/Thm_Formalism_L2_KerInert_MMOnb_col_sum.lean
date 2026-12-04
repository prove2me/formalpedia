-- Prove2me | Theorems.hex_3d.hex_df.Thm_Formalism_L2_KerInert_MMOnb_col_sum
-- name    : Formalism.L2.KerInert.MMOnb.col_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:18:04.508583+00:00
-- url     : https://prove2.me/theorems/3ddfc927-564b-5240-9c38-10cee18ef94f
-- title:
--   MMOnb: col sum
-- statement:
--   The MMOnb construction uses the col sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L293-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L293-L309

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}

theorem Formalism.L2.KerInert.MMOnb.col_sum {F : Type*} [Field F] (Q : Matrix (Fin 4) (Fin 4) ℤ) (N : ℤ)
    (hQ : ∀ j j', ∑ k, Q k j * Q k j' = N * if j = j' then 1 else 0) (T : Fin 2 × Fin 2 → F) (ac : Fin 2 × Fin 2) (z : F) :
    ∑ k, (∑ pc, T pc * (Q k (pos pc) : F)) * ((Q k (pos ac) : F) * z) = T ac * (N : F) * z := by sorry
