-- Prove2me | Theorems.hex_29.hex_57.Thm_Formalism_L2_DIV_DefFam3_stable3_lifts
-- name    : Formalism.L2.DIV.DefFam3.stable3_lifts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:19:33.112203+00:00
-- url     : https://prove2.me/theorems/295794c7-b3bb-5d67-b25a-f2fbe2af1bbd
-- title:
--   Def Fam3: stable3 lifts
-- statement:
--   The Def Fam3 construction uses the stable3 lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L371-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/InertPartitionLePartF.lean#L371-L372

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.DefFam3
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 I0 Ty T J : Type} [Fintype J] (F3 : DefFam3 K G Pl0 I0 Ty T J)
variable {F3}

theorem Formalism.L2.DIV.DefFam3.stable3_lifts {Zs : DefSub F3.amb3} (hst : Zs.Stable) (j : J) (t : T) : (F3.LI j t).Stable3 (Zs.Zl j t) := by sorry
