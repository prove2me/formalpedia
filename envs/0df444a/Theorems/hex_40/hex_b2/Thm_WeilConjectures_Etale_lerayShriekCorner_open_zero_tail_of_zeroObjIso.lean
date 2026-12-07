-- Prove2me | Theorems.hex_40.hex_b2.Thm_WeilConjectures_Etale_lerayShriekCorner_open_zero_tail_of_zeroObjIso
-- name    : WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_of_zeroObjIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-04T11:52:27.275418+00:00
-- url     : https://prove2.me/theorems/40b26fcd-6d32-56bc-bfc8-940117b4a18e
-- title:
--   Final step of the computation of the Leray corner with an open first step, ends read by identity isomorphisms
-- statement:
--   Let $\iota:X\to Y$ and $k:Y\to Q$ be open immersions, $q:Q\to S$ any morphism, $G$ a diagram of abelian étale sheaves on $X$, $x$ an object and $n\in\mathbb N$. A composite of canonical identifications $R^n(k\iota,q)_!G_x\to R^n(k,q)_!R^0(\iota,1_Y)_!G_x$ assembled in the derived category (through $H^n(Rq_*(-))$ of the composition isomorphism $(k\iota)_!\cong k_!\iota_!$ on $D^+$, of $R(1_Y)_*\cong\mathrm{id}$, of the single-complex identifications and of the shift identification in degree $0$) equals the direct composite: $R^nq_*$ of $(k\iota)_!G_x\cong k_!\iota_!G_x$ (`shriekCompIso`), followed by $R^n(k,q)_!$ of $\iota_!G_x\cong R^0(\iota,1_Y)_!G_x$, with its two ends read through the identity isomorphisms `rfShriekObjIso` and `rfShriekZeroObjIso`.
--
--   **Formalization Note.** This is the same assertion as `lerayShriekCorner_open_zero_tail`, with the ends of the right-hand side read by identity isomorphisms.
--
--   **Formalization Note.** Same assertion as `lerayShriekCorner_open_zero_tail_of_objIso`; the last arrow of the left-hand side is preceded by the identity isomorphism `rfShriekZeroObjIso`, so that consecutive arrows have literally matching types.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.8, pp. 216–219; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.5, p. 215. J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.4)$_*$, p. 110, and (3.6.10), p. 115 (the derived functors form $\Delta$-pseudofunctors). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "pPSC" => WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.r2cShriekLimits
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.lerayShriekCorner_open_zero_tail_of_zeroObjIso {X Y S Q : Scheme.{0}} (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k]
    (q : Q ⟶ S) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X) (x : D) (n : ℕ) :
    (shriekHigherNatIso (ι ≫ k) q n).inv.app (G.obj x) ≫
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
          ((derivedPush q).map ((pPSC ι k).hom.app ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))) ≫
        (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
            ((derivedPush q).map
              ((pullPlus (shriek k)).map
                ((pushIdPlus Y).inv.app ((pullPlus (shriek ι)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x))))) ≫
          (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
              ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
            (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                ((derivedPush q).map
                  ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
                    (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
                      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
              (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map
                  ((exactPlusSingleNatIso (shriek k) 0).inv.app
                    ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) ≫
                (derivedShriekHigher k q (n : ℤ)).map
                    ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map
                      ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app
                        ((shriek ι).obj (G.obj x))) ≫
                  (derivedShriekHigher k q (n : ℤ)).map (rfShriekZeroObjIso ι (G.obj x)).inv ≫
                    (shriekHigherNatIso k q n).hom.app ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) =
    (rfShriekObjIso (ι ≫ k) q n (G.obj x)).hom ≫ ((higherDirectImage q n).map ((shriekCompIso ι k).hom.app (G.obj x)) ≫
      (RfShriek.higher k q n).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x)))) ≫
      (RfShriek.higher k q n).map (rfShriekZeroObjIso ι (G.obj x)).inv := by sorry
