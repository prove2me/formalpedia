-- Prove2me | solution 1 for Formalism.IndefR.CxPass.lift_good_part_complex_eq_range_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:11:28.398841+00:00
-- url     : https://prove2.me/submissions/8d7e7446-5133-422f-bb40-b26566d71352

import Mathlib
import Definitions.hex_67.hex_8a.Def_Formalism_LocalToGlobal_IndefiniteReal_PrimitiveStatementsWithPassage
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Theorems.hex_1f.hex_8c.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_range_opV
import Theorems.hex_c0.hex_66.Thm_Formalism_IndefR_CxPass_LevelOperators_goodR_eq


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
namespace Formalism.IndefR.CxPass
theorem _root_.solution {j : A3.fam3.base3.J} {t : A3.fam3.base3.Tup} {ρ : G → X.FLC j t →ₗ[ℂ] X.FLC j t}
    {gW : Representation ℂ G (X.W j)}
    (H : Hyp A3.fam3.base3.v0.embedding (X.jL j t) (A3.fam3.F.L j t).r ρ gW (X.θ' j t)) {cv : CrdV A3.fam3.amb3} {b : Bool}
    {ℓ : Lvl K G} (hv : cv.v0L X.zs b j t = BlockGood.goodR (A3.fam3.F.L j t) ℓ) :
    X.goodPartComplexPoints cv b j t = LinearMap.range (opV A3.fam3.base3.v0.embedding ρ (goodAt ℓ.X ℓ.P ℓ.ψ)) := by
  show Submodule.span ℂ ((X.jL j t) '' (cv.v0L X.zs b j t : Set (A3.fam3.amb3.FL j t))) = _
  rw [hv, goodR_eq, H.range_opV]
end Formalism.IndefR.CxPass
