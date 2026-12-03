-- Prove2me | Theorems.hex_1c.hex_e7.Thm_Formalism_MainNotions_N_KOrb_prim_pow_eq
-- name    : Formalism.MainNotions.N.KOrb.prim_pow_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:44:23.930596+00:00
-- url     : https://prove2.me/theorems/1ce70027-c239-5aed-b954-532f56ff5b4d
-- title:
--   KOrb: prim pow eq
-- statement:
--   The KOrb construction uses the prim pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L209-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/EKSymmCont.lean#L209-L215

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_e7.hex_33.Def_Formalism_AdmissibleDesigns_ExistsWildInertiaCyclotomicGenerator
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Definitions.hex_91.hex_5c.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_GlobAlgGoodO
import Definitions.hex_ab.hex_30.Def_Formalism_AdmissibleDesigns_EKSymmCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KOrb
open Module Formalism.MainNotions.N.KHf Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.KOrb.prim_pow_eq {F : Type} [Field F] {z : F} {k a b : ℕ} (hk : k ≠ 0) (hz : IsPrimitiveRoot z k)
    (h : z ^ a = z ^ b) : ∃ q : ℤ, (b : ℤ) - a = k * q := by sorry
