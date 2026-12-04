-- Prove2me | Theorems.hex_15.hex_6d.Thm_Formalism_IndefR_U2_unitary_two_package
-- name    : Formalism.IndefR.U2.unitary_two_package
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:28.388154+00:00
-- url     : https://prove2.me/theorems/156d97f3-d1e5-51ae-88c7-26983e00d62b
-- title:
--   U2: unitary two package
-- statement:
--   The U2 construction uses the unitary two package property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/UnitaryTwoPackage.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/UnitaryTwoPackage.lean#L48-L52

import Mathlib
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Definitions.hex_aa.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_Decomp
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
import Definitions.hex_f9.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}

theorem Formalism.IndefR.U2.unitary_two_package : @UnitaryTwoPackageStatement K _ _ _ G _ _ Pl0 I0 Ty T m := by sorry
