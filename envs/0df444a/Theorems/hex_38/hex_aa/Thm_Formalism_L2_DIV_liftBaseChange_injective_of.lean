-- Prove2me | Theorems.hex_38.hex_aa.Thm_Formalism_L2_DIV_liftBaseChange_injective_of
-- name    : Formalism.L2.DIV.liftBaseChange_injective_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:32:07.537794+00:00
-- url     : https://prove2.me/theorems/38aa1008-dbd0-5f8a-8d0d-846ff83087f3
-- title:
--   DIV: lift Base Change injective of
-- statement:
--   The DIV construction uses the lift Base Change injective of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L142-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/TiedLemmas.lean#L142-L160

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open TensorProduct Formalism.BasicNotions.Rows

theorem Formalism.L2.DIV.liftBaseChange_injective_of {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] [Algebra O ℂ] [Algebra R ℂ]
    [IsScalarTower O R ℂ] [AddCommGroup W] [Module ℂ W] [Module O W] [Module R W] [IsScalarTower O ℂ W]
    [IsScalarTower R ℂ W] [IsScalarTower O R W] (M : Submodule O W) [Module.Flat O M]
    (hC : Function.Injective (M.subtype.liftBaseChange ℂ)) (hR : Function.Injective (algebraMap R ℂ)) :
    Function.Injective (M.subtype.liftBaseChange R) := by sorry
