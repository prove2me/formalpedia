-- Prove2me | Theorems.hex_47.hex_61.Thm_Formalism_L2_DIV_DefFam_comap_ok
-- name    : Formalism.L2.DIV.DefFam.comap_ok
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:14:44.091131+00:00
-- url     : https://prove2.me/theorems/4761dbe5-29e4-57b2-a03b-32e29be97b62
-- title:
--   Def Fam: comap ok
-- statement:
--   The Def Fam construction uses the comap ok property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/ColumnFamilyPlaceCharacterComap.lean#L29-L35

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
open Formalism.L2.DIV.DefFam
variable {T T' J : Type} (F : DefFam K G Pl0 T J)

theorem Formalism.L2.DIV.DefFam.comap_ok [Fintype J] {s : ℕ} (h : F.Ok s) {f : T' → T} (hf : Function.Injective f) (μ0' : T') :
    (F.comap f μ0').Ok s := by sorry
