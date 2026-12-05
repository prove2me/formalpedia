-- Prove2me | Theorems.hex_3c.hex_9b.Thm_Formalism_L2_KerInert_MMOnb_coord_of_OK
-- name    : Formalism.L2.KerInert.MMOnb.coord_of_OK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:22:11.062161+00:00
-- url     : https://prove2.me/theorems/3c9b3c84-ec83-585a-b2d5-9294f950b0c2
-- title:
--   MMOnb: coord of OK
-- statement:
--   The MMOnb construction uses the coord of OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L750-L773
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/GlobalOrthonormalBasisFour.lean#L750-L773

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
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits

theorem Formalism.L2.KerInert.MMOnb.coord_of_OK (D : D7) (w : 𝓞 D.host.K) (a b' : ℚ)
    (hw : (((w : D.host.K)) : D.host.E) = (a : D.host.E) + (b' : D.host.E) * D.host.sqd) :
    (∃ z : ℤ, 2 * a = z) ∧ (∃ z : ℤ, 2 * D.host.d * b' = z) := by sorry
