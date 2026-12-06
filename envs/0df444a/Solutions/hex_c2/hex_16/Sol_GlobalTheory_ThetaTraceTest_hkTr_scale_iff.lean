-- Prove2me | solution 1 for GlobalTheory.ThetaTraceTest.hkTr_scale_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:44:09.591708+00:00
-- url     : https://prove2.me/submissions/24a395ff-e3d9-43b0-8fc9-c68d998e9c00

import Mathlib
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsThetaTraceMulTIff
import Theorems.hex_23.hex_5e.Thm_GlobalTheory_ThetaTrace_sec_ext
import Theorems.hex_64.hex_5a.Thm_GlobalTheory_ThetaTraceTest_isThetaTrace_mulT_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open GlobalTheory GlobalTheory.ThetaTraceTest
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
theorem solution {p : ℕ} (hp : 1 ≤ p) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra c.F Ω] (y : FrPt Xo c Ω)
    (u : LB.Sec (PPx y.x)) (hu : ∀ s' : LB.Sec (PPx y.x), ∃! a : Ω, ∀ i, s'.f i = scal y.x a i * u.f i)
    (a : Ω) (ha : ∀ i, u.f i = scal y.x a i * y.s.f i) :
    hkTr Xo c p Ω y (scale y u hu) ((conj y.x y.x).symm (mulT Xo.univ.t.G (Over.mk y.x) p).left) ↔ a = 1 := by
  have e : hkTr Xo c p Ω y (scale y u hu) ((conj y.x y.x).symm (mulT Xo.univ.t.G (Over.mk y.x) p).left) ↔
      u = y.s := by
    rw [← isThetaTrace_mulT_iff hp y.x y.s u]
    show IsThetaTrace _ _ (conj y.x y.x ((conj y.x y.x).symm _)) p y.s u ↔ _
    rw [Equiv.apply_symm_apply]
  have h1 : ∀ i, y.s.f i = scal y.x 1 i * y.s.f i := fun i => by
    simp [Formalism.L2.Pj.scal, liftFun]
  rw [e]
  constructor
  · rintro rfl
    exact (y.gen y.s).unique ha h1
  · rintro rfl
    exact sec_ext fun i => (ha i).trans (h1 i).symm
