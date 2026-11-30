-- Prove2me | solution 1 for GlobalTheory.NullNorm.value_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:07:22.830315+00:00
-- url     : https://prove2.me/submissions/f42e164a-3183-42c0-a10b-907a71c8265e

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormGenEqConstMul
import Definitions.hex_07.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_NormNullValEqNormTheta
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.NullNorm
namespace GlobalTheory.NullNorm
theorem _root_.solution {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {a : ℤ} {T : Over S}
    {s : LB.Sec (Out.LPow A L a T)} {y : T ⟶ A}
    {τ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => y.left) (fun _ => a))} {v : Γ(T.left, ⊤)}
    (h : Out.IsValueAt A L a s y τ v) {Z : Scheme.{0}} (r : Z ⟶ T.left) (z : Z) {J} (hJ : Good L z J) :
    sval (L := L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => a) s (r ≫ (Out.ptSecT A y).left) z J =
      gs r z ⊤ v * (val τ r z J).val := by
  let j : Fin 1 → L.ι := fun _ => J (r ≫ y.left)
  have hz : r z ∈ LB.wchart L (fun _ : Fin 1 => y.left) j := hJ.mem _ r
  have e := congrArg (gs r z (LB.wchart L (fun _ : Fin 1 => y.left) j)) (h j)
  have a₂ := (gs_res r z (Out.val_le A L y j) hz (((Out.ptSecT A y).left.app _).hom (s.f j))).trans
    (gs_pull r (Out.ptSecT A y).left z (LB.wchart L (fun _ : Fin 1 => (snd T A).left) j) (Out.val_le A L y j hz) _)
  have a₃ := sval_of (L := L) (φ := fun _ : Fin 1 => (snd T A).left) (ε := fun _ => a) s
    (r ≫ (Out.ptSecT A y).left) z J j
    (fun _ => congrArg J (by rw [Category.assoc, ← Over.comp_left, Out.ptSecT, lift_snd]))
  exact a₃.trans (a₂.symm.trans (e.trans ((gs_mul r z _ hz _ _).trans
    (congrArg₂ (· * ·) (gs_res r z le_top hz _) (gs_unit r z _ hz _)))))
end GlobalTheory.NullNorm
