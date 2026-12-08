-- Prove2me | Theorems.hex_29.hex_fa.Thm_Formalism_L2_KerInert_delta_ne_of_base
-- name    : Formalism.L2.KerInert.delta_ne_of_base
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:56:46.076877+00:00
-- url     : https://prove2.me/theorems/29fa09a1-c187-5cf4-8126-02e22a4cdd60
-- title:
--   Ker Inert: delta ne of base
-- statement:
--   The Ker Inert construction uses the delta ne of base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L328-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L328-L341

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions Formalism.FrobeniusOrbits
open Formalism.L2.Th1.H (cmL CmOK)

theorem Formalism.L2.KerInert.delta_ne_of_base {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Formalism.L2.Ker.Base D cc δ) : δ ≠ 0 := by sorry
