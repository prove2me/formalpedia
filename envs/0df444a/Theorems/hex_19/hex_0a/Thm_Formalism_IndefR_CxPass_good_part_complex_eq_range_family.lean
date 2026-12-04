-- Prove2me | Theorems.hex_19.hex_0a.Thm_Formalism_IndefR_CxPass_good_part_complex_eq_range_family
-- name    : Formalism.IndefR.CxPass.good_part_complex_eq_range_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T12:50:01.50986+00:00
-- url     : https://prove2.me/theorems/190aec79-7cf2-5ea1-b392-328de1b94316
-- title:
--   Cx Pass: good part complex eq range family
-- statement:
--   The Cx Pass construction uses the good part complex eq range family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L105-L110

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
  {A3 : FamIn3 K G Pl0 I0 Ty T m} {X : CxData A3.fam3.amb3}
  {P1 : Subgroup G} {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs)}
  {Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)} {Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3}
open LevelOperators

theorem Formalism.IndefR.CxPass.good_part_complex_eq_range_family {t : A3.fam3.base3.Tup} {ρ : G → X.FC t →ₗ[ℂ] X.FC t} {gE : Representation ℂ G X.EE}
    (H : Hyp A3.fam3.base3.v0.embedding (X.jR t) (A3.fam3.F.R t).r ρ gE (X.Θ t)) {cv : CrdV A3.fam3.amb3} {b : Bool}
    {ℓ : Lvl K G} (hv : cv.v0R X.zs b t = BlockGood.goodR (A3.fam3.F.R t) ℓ) :
    X.V0C cv b t = LinearMap.range (opV A3.fam3.base3.v0.embedding ρ (goodAt ℓ.X ℓ.P ℓ.ψ)) := by sorry
