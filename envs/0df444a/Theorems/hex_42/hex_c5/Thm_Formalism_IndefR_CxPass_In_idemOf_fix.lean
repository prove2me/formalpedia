-- Prove2me | Theorems.hex_42.hex_c5.Thm_Formalism_IndefR_CxPass_In_idemOf_fix
-- name    : Formalism.IndefR.CxPass.In.idemOf_fix
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:34:20.231178+00:00
-- url     : https://prove2.me/theorems/42c5b98b-611f-5551-8c4e-b5310fdbb983
-- title:
--   In: idem Of fix
-- statement:
--   The In construction uses the idem Of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassGood.lean#L98-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/CxPassGood.lean#L98-L119

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4f.hex_5c.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)

theorem Formalism.IndefR.CxPass.In.idemOf_fix {s : ℕ} (hok : I.A.fam.Ok s)
    (x : Fin ((I.A.fam.R I.A.fam.base.μ0).dZ (I.A.fam.lvl ⊥ 1) (I.X.zs.Z I.A.fam.base.μ0)) → K) :
    ∑ g : G, (idemOf I.A.fam.X).coeff g •
        (I.A.fam.R I.A.fam.base.μ0).r g ((I.A.fam.R I.A.fam.base.μ0).toF (I.A.fam.lvl ⊥ 1) (I.X.zs.Z I.A.fam.base.μ0) x) =
      (I.A.fam.R I.A.fam.base.μ0).toF (I.A.fam.lvl ⊥ 1) (I.X.zs.Z I.A.fam.base.μ0) x := by sorry
