-- Prove2me | solution 1 for GlobalTheory.ConjScalarCoord.liftWeight_complexPoint_eq_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:36:53.671481+00:00
-- url     : https://prove2.me/submissions/2baeef60-bd43-497f-bfcc-84ae433cb5ed

import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_9d.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ConjScalarThm
import Definitions.hex_8c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftWeightComplexPointEqTwist
import Theorems.hex_12.hex_6b.Thm_GlobalTheory_ConjScalarCoord_wC_cpt
import Theorems.hex_41.hex_a0.Thm_GlobalTheory_ConjScalarCoord_sqrt_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.ConjScalarCoord
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T0 : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (b : Bool)
namespace GlobalTheory.ConjScalarCoord
theorem _root_.solution (j : Fin D.R.m) (c : Fin ((R.toCx3 F).dW b j) → D.what₂.LL) :
    (Tw.out (s := twAt D.what₂.embLL A3.A.v0) ((R.toCx3 F).w0C b j (cpt A3.A.v0.embedding c)) : (R.HW j (sg0 D A3.A)).H) =
      (R.FW j).j (sg0 D A3.A) (∑ k, c k • R.toRealDat.bL F.lv2 b j k) := by
  have e : (Tw.out (s := twAt D.what₂.embLL A3.A.v0) ((R.toCx3 F).w0C b j (cpt A3.A.v0.embedding c)) : (R.HW j (sg0 D A3.A)).H) =
      ((Real.sqrt (RealDat.nP F.lv2 b) : ℝ) : ℂ) • ((Tw.out (s := twAt D.what₂.embLL A3.A.v0)
        ((R.toCx3 F).wC b j A3.A.v0 (cpt A3.A.v0.embedding c)) :
          R.toRealDat.WS F.lv2 b j (sgAt D.what₂.embLL A3.A.v0)) : (R.HW j (sgAt D.what₂.embLL A3.A.v0)).H) := rfl
  rw [e, wC_cpt, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ (sqrt_ne F b), one_smul]
end GlobalTheory.ConjScalarCoord
