-- Prove2me | Theorems.hex_1f.hex_8a.Thm_Formalism_IndefR_CxPass_rationality_at_level
-- name    : Formalism.IndefR.CxPass.rationality_at_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:55:31.200141+00:00
-- url     : https://prove2.me/theorems/1f8adb26-8b48-5c26-a1d2-8dea10c97f53
-- title:
--   Cx Pass: rationality at level
-- statement:
--   The Cx Pass construction uses the rationality at level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L112-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LiftGoodPartComplexEqRangeFamily.lean#L112-L127

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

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

theorem Formalism.IndefR.CxPass.rationality_at_level {t : A3.fam3.base3.Tup} {ρ : G → X.FC t →ₗ[ℂ] X.FC t} {gE : Representation ℂ G X.EE}
    (H : Hyp A3.fam3.base3.v0.embedding (X.jR t) (A3.fam3.F.R t).r ρ gE (X.Θ t)) (hRZ : X.RatZ) {cv : CrdV A3.fam3.amb3}
    {b : Bool} (ℓ : Lvl K G) (hℓ : ∀ χ ∈ ℓ.X, IsAbsIrrChar χ) (hv : cv.v0R X.zs b t = BlockGood.goodR (A3.fam3.F.R t) ℓ) :
    Submodule.span ℂ (Set.range fun x : Fin ((A3.fam3.F.R t).dZ ℓ (X.Z t)) → K => X.jR t ((A3.fam3.F.R t).toF ℓ (X.Z t) x)) =
      LinearMap.range (LinearMap.adjoint (X.Θ t)) ⊓ X.V0C cv b t := by sorry
