-- Prove2me | Theorems.hex_46.hex_1a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cross_global_of
-- name    : ReciprocityTheory.ChartRestriction.G.DVR.cross_global_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:23.742188+00:00
-- url     : https://prove2.me/theorems/461a6c72-5eea-595e-a3ba-cac2585cbf28
-- title:
--   DVR: cross global of
-- statement:
--   The DVR construction uses the cross global of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/SecZeroOfThickZero.lean#L35-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/DiscreteValuationRings/SecZeroOfThickZero.lean#L35-L135

import Definitions.hex_7c.hex_62.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsAtScale
import Definitions.hex_6c.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_MemPowOfThickZero
import Definitions.hex_bd.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_HrelPf
import Definitions.hex_f2.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SecZeroOfThickZero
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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
set_option maxHeartbeats 1000000

theorem ReciprocityTheory.ChartRestriction.G.DVR.cross_global_of (hLaws : Laws) {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {H : Geo.Tor.Host E} {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))} (P : Geo.Tor.PELUnif (maximalIdeal V) t)
    (a : NumberField.RingOfIntegers E) (N : ℕ)
    (hN : letI := H.starRing; a * star a = (N : NumberField.RingOfIntegers E)) (hN0 : 0 < N) {k : ℕ}
    (hCV : letI := H.starRing; ∀ (e : ℕ)
      (X : LB.Gen (LB.LinComb P.D.toPre.P.L ![𝟙 P.D.toPre.P.A.left, (P.oD.onB.act a).left]
        ![((k * N : ℕ) : ℤ), -(k : ℤ)])), X.IsGen →
      ∀ (uR : LB.Gen (LB.LinComb P.D.toPre.P.L
        (rosatiφ P.D.toPre.P.A (P.oD.onB.act (star a)) (P.oD.onB.act a)) rosatiε)), uR.IsGen →
      LB.Gen.Corr P.D.toPre.P.L _ _ _ _ (LB.pullGen P.D.toPre.P.L _ _ uR (zero2 P.D.toPre.P.A))
        (LB.oneGen P.D.toPre.P.L) →
      Function.Injective (fun χ : P.D.toPre.X => star a • χ) →
      ∀ (σ'' : Fin 2 → LB.Sec (LB.LinComb P.U.LG.L (K := Fin 1) (fun _ => 𝟙 t.G.left)
          (fun _ => ((k * N : ℕ) : ℤ))))
        (τ : Fin 2 → LB.Sec (LB.LinComb P.U.LG.L (K := Fin 1) (fun _ => 𝟙 t.G.left) (fun _ => (k : ℤ))))
        (f'' : Fin 2 → ∀ α : P.D.toPre.X, P.D.toPre.SecB (k * N) α)
        (f : Fin 2 → ∀ α : P.D.toPre.X, P.D.toPre.SecB k α),
      (∀ i, P.U.ExpandsAt e (k * N) (σ'' i) (f'' i)) → (∀ i, P.U.ExpandsAt e k (τ i) (f i)) →
      (∀ i χ, ∃ u : LB.Gen (LB.LinComb P.D.toPre.P.L
          (Sum.elim (P.D.toPre.famφB (star a • χ)) (fun i => (P.oD.onB.act a).left ≫ P.D.toPre.famφB χ i))
          (pullε k N)),
        u.IsGen ∧
        LB.Gen.Corr P.D.toPre.P.L _ _ _ _ u (LB.mulGen P.D.toPre.P.L _ _ _ _ X
          (LB.pullGen P.D.toPre.P.L _ _ uR (lift (toUnit P.D.toPre.P.A ≫ P.D.toPre.c χ) (𝟙 P.D.toPre.P.A)).left)) ∧
        GeneratorPullback.SecRel P.D.toPre.P.L (P.D.toPre.famφB (star a • χ)) (DegPre.famε (k * N))
          (f'' i (star a • χ)) (P.D.toPre.famφB χ) (DegPre.famε k) (f i χ) (P.oD.onB.act a).left
          (Sum.elim (P.D.toPre.famφB (star a • χ)) (fun i => (P.oD.onB.act a).left ≫ P.D.toPre.famφB χ i))
          (pullε k N) u) →
      (∀ i β, (∀ χ, β ≠ star a • χ) → ∀ j, (f'' i β).f j = 0) →
      ∀ j, ((fstG (maximalIdeal V) e t.G).left.app _).hom
        ((mulSec P.U.LG.L _ _ _ _ (σ'' 0) (pullSec P.U.LG.L _ _ (τ 1) (t.act.act a).left)).f j -
          (mulSec P.U.LG.L _ _ _ _ (σ'' 1) (pullSec P.U.LG.L _ _ (τ 0) (t.act.act a).left)).f j) = 0)
    (s : Fin 2 → P.U.SecK k) (F : Fin 2 → Fam P.D.toPre (FractionRing V) k) (hs : ∀ i, P.U.Expands k (s i) (F i))
    (s'' : Fin 2 → P.U.SecK (k * N)) (F'' : Fin 2 → Fam P.D.toPre (FractionRing V) (k * N))
    (hs'' : ∀ i, P.U.Expands (k * N) (s'' i) (F'' i))
    (hPA : letI := H.starRing; ∀ i, PullAl P.D (FractionRing V) P.oD a k N (F i) (F'' i)) :
    ∀ j, (mulSec P.U.LG.L _ _ _ _ (s'' 0) (pullSec P.U.LG.L _ _ (s 1) (endK (t.act.act a)))).f j =
      (mulSec P.U.LG.L _ _ _ _ (s'' 1) (pullSec P.U.LG.L _ _ (s 0) (endK (t.act.act a)))).f j := by sorry
