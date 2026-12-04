-- Prove2me | Theorems.hex_25.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hrel_integral_pf
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.hrel_integral_pf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:27.074562+00:00
-- url     : https://prove2.me/theorems/250bef85-b589-5a34-806f-18a0d9bb8284
-- title:
--   DVR: hrel integral pf
-- statement:
--   The DVR construction uses the hrel integral pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/HrelPf.lean#L133-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/HrelPf.lean#L133-L278

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_27.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_RValuePf
import Definitions.hex_9f.hex_45.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdNeg
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_7b.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdScalB
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
variable (D : DegData V (maximalIdeal V)) {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]

theorem ReciprocityTheory.ChartRestriction.G.DVR.hrel_integral_pf (hGF : GlobalFnsSt) (oa : D.toPre.OAct O) (a : O) (N : ℕ) (hN : a * star a = (N : O))
    (hN1 : 1 ≤ N) (k : ℕ)
    (X : LB.Gen (LB.LinComb D.toPre.P.L (K := Fin 2) ![𝟙 D.toPre.P.A.left, (oa.onB.act a).left]
      ![((k * N : ℕ) : ℤ), -(k : ℤ)])) (hX : X.IsGen)
    (hXn : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ X (eSec D.toPre.P.A))
      (GeneratorPullback.powGen D.toPre.P.L _ _ D.toPre.rig (k * (N - 1))))
    (uR : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε))
    (huR : uR.IsGen)
    (huR0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ uR (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L))
    (F : Fam D.toPre (FractionRing V) k) (F'' : Fam D.toPre (FractionRing V) (k * N))
    (hPA : PullAl D (FractionRing V) oa a k N F F'') (lam : V)
    (f : ∀ α : D.toPre.X, D.toPre.SecB k α) (f'' : ∀ α : D.toPre.X, D.toPre.SecB (k * N) α)
    (hf : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε k) (F.s α)
      (D.toPre.famφB α) (DegPre.famε k) (f α) (DegPre.prB D.toPre (FractionRing V)).left
      (scal (DegPre.BF D.toPre (FractionRing V)).hom lam))
    (hf'' : ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing V) α) (DegPre.famε (k * N)) (F''.s α)
      (D.toPre.famφB α) (DegPre.famε (k * N)) (f'' α) (DegPre.prB D.toPre (FractionRing V)).left
      (scal (DegPre.BF D.toPre (FractionRing V)).hom lam)) :
    (∀ χ, ∃ u : LB.Gen (LB.LinComb D.toPre.P.L
        (Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)) (pullε k N)),
      u.IsGen ∧
      LB.Gen.Corr D.toPre.P.L _ _ _ _ u (LB.mulGen D.toPre.P.L _ _ _ _ X
        (LB.pullGen D.toPre.P.L _ _ uR (lift (toUnit D.toPre.P.A ≫ D.toPre.c χ) (𝟙 D.toPre.P.A)).left)) ∧
      GeneratorPullback.SecRel D.toPre.P.L (D.toPre.famφB (star a • χ)) (DegPre.famε (k * N))
        (f'' (star a • χ)) (D.toPre.famφB χ) (DegPre.famε k) (f χ) (oa.onB.act a).left
        (Sum.elim (D.toPre.famφB (star a • χ)) (fun i => (oa.onB.act a).left ≫ D.toPre.famφB χ i)) (pullε k N) u) ∧
    ∀ β, (∀ χ, β ≠ star a • χ) → ∀ j, (f'' β).f j = 0 := by sorry
