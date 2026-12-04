-- Prove2me | Theorems.hex_10.hex_49.Thm_Formalism_IndefR_U2_opAll_goodR
-- name    : Formalism.IndefR.U2.opAll_goodR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:06:28.483323+00:00
-- url     : https://prove2.me/theorems/1049e436-f470-5303-9ab7-134f4fa01057
-- title:
--   U2: op All good R
-- statement:
--   The U2 construction uses the op All good R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/PairingCommutesLiftOperators.lean#L59-L73

import Mathlib
import Definitions.hex_c6.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_LiftHeckeOperators
import Definitions.hex_3b.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_MajAtEqZeroOfMemQpOfNe
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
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
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}

theorem Formalism.IndefR.U2.opAll_goodR {s : ℕ} (hok : A3.fam3.Ok3 s) (hH : ∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint)
    (j : Fin m) (ℓ : Lvl K G) (hℓ : ℓ.X = A3.A.fam.X) (i : (A3.liftI j A3.A.fam.μ0).OpIx)
    {f : A3.fam3.amb3.FL j A3.A.fam.μ0} (hf : f ∈ BlockGood.goodR (A3.A.fam.L j A3.A.fam.μ0) ℓ) :
    (A3.liftI j A3.A.fam.μ0).opAll i f ∈ BlockGood.goodR (A3.A.fam.L j A3.A.fam.μ0) ℓ := by sorry
