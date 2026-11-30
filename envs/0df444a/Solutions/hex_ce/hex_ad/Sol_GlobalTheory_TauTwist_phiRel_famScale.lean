-- Prove2me | solution 1 for GlobalTheory.TauTwist.phiRel_famScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:22:36.715128+00:00
-- url     : https://prove2.me/submissions/b9919445-4d1f-46a6-b94d-791937b573dc

import Mathlib
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Definitions.hex_f5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PhiRelFamScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {ψ : PsiFam D} {hψ : ∀ χ, (ψ χ).IsGen}
  {F : Type} [Field F] [Algebra (FractionRing R) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ} {k : ℕ}
  {r : D.X → D.X → Fˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y)) (hr : IsRootForm O k t r)
namespace GlobalTheory.TauTwist
theorem _root_.solution (p : QkPt D F k)
    (v : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) {s s' : Fam D F k}
    (h : PhiRel D F k p v s s') :
    PhiRel (withPsi D ψ hψ) F k (qkScale hw ht hq hr hψ p) (scaleGen (unitOn (r p.y (w • p.y))) v)
      (famScale hw ht hq hr hψ s) (famScale hw ht hq hr hψ s') := fun α => by
  refine secRel_scale D.P.isLB (fst (TF (R := R) F) D.P.A).left
    (congrArg (fun q => q.left) (lift_fst _ _ : DegPre.trPt D F p.g.b ≫ _ = _))
    (congrArg (fun q => q.left) (lift_fst _ _ : DegPre.zF D F ≫ _ = _)) _ _
    (c := r p.y α * r p.y (w • p.y)) ?_ (fun y J hJ => ?_) (h α)
  · show r (α + p.y) (w • (α + p.y)) = _
    rw [hr.1.refine_add hw, hr.1.symm α p.y]
    ac_rfl
  · refine (val_mul hJ _ _ _).trans ((congrArg₂ (· * ·) (val_scale (r p.y α) (p.g.s α) _ hJ)
      (val_scale (r p.y (w • p.y)) v _ hJ)).trans (Eq.trans ?_ (congrArg₂ (· * ·) rfl (val_mul hJ _ _ _).symm)))
    rw [map_mul, _root_.mul_mul_mul_comm]
end GlobalTheory.TauTwist
