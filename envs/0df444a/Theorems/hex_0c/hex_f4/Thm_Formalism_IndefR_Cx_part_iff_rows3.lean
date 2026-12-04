-- Prove2me | Theorems.hex_0c.hex_f4.Thm_Formalism_IndefR_Cx_part_iff_rows3
-- name    : Formalism.IndefR.Cx.part_iff_rows3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T12:57:15.900807+00:00
-- url     : https://prove2.me/theorems/0cf4ab3f-690b-5cf3-a051-c3f2d1af4f0c
-- title:
--   Cx: part iff rows3
-- statement:
--   The Cx construction uses the part iff rows3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L100-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftCoordinatesInGoodPartFamily.lean#L100-L112

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_58.hex_8c.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartFamily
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
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
variable {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}

theorem Formalism.IndefR.Cx.part_iff_rows3 (hR : X.KFormR) (hst : X.zs.Stable) {s : ℕ} (hOk : A3.fam3.Ok3 s)
    {hE : ∀ t, (A3.rowI t).OpIx → Module.End ℂ X.EE} (hH : HeckeIntertwiningDefinite A3 X hE) (p : A3.fam3.base3.Ix)
    (ℓ : Lvl K G) (y : Fin ((A3.fam3.F.R A3.fam3.F.μ0).dZ ℓ (X.Z A3.fam3.F.μ0)) → K) :
    y ∈ (A3.fam3.RI A3.fam3.F.μ0).part3 ℓ (X.Z A3.fam3.F.μ0) p.1 ↔
      X.Θ A3.fam3.F.μ0 (X.jR A3.fam3.F.μ0 ((A3.fam3.F.R A3.fam3.F.μ0).toF ℓ (X.Z A3.fam3.F.μ0) y)) ∈ X.EEp p := by sorry
