-- Prove2me | solution 1 for GlobalTheory.ZH.LabelMap.pow_eq_one_of_qkAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:38:17.028157+00:00
-- url     : https://prove2.me/submissions/ec7cb9c9-40cc-48d5-90d3-9e3f532b08d1

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_f8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelMapTorsionCharacters
import Theorems.hex_a4.hex_9d.Thm_GlobalTheory_TorusExt_qkAdd_qkAdd
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.LabelMap
attribute [local instance] TorusExt.gtGroup
namespace GlobalTheory.ZH.LabelMap
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F]
    [Algebra (FractionRing R) F] (hB : D.TauBimult) {k : ℕ} {M : Type} [Group M] (f : QkPt D F k → M)
    (heq : ∀ q q', QkPt.Equiv D F q q' → f q = f q') (hadd : ∀ q q' q'', QkAdd q q' q'' → f q'' = f q * f q')
    (q : QkPt D F k) : f q ^ k = 1 := by
  have fz : f (TorusExt.qkZero hB F k) = 1 := by
    have e := hadd _ _ _ (TorusExt.qkAdd_qkAdd hB (TorusExt.qkZero hB F k) (TorusExt.qkZero hB F k))
    rw [show TorusExt.qkAdd hB (TorusExt.qkZero hB F k) (TorusExt.qkZero hB F k) = TorusExt.qkZero hB F k from
      TorusExt.qk_ext (add_zero _) (add_zero _)] at e
    exact mul_eq_left.1 e.symm
  let m : ℕ → QkPt D F k := fun n => TorusExt.qkMk hB (n • q.y) (n • q.g) (by
    rw [smul_comm, TorusExt.qk_nsmul hB, map_nsmul])
  have hm : ∀ n, f (m n) = f q ^ n := fun n => by
    induction n with
    | zero => exact (congrArg f (TorusExt.qk_ext (zero_nsmul _) (zero_nsmul _))).trans (fz.trans (pow_zero _).symm)
    | succ n ih =>
      rw [pow_succ, ← ih, ← hadd _ _ _ (TorusExt.qkAdd_qkAdd hB _ _)]
      exact congrArg f (TorusExt.qk_ext (succ_nsmul _ _) (succ_nsmul _ _))
  rw [← hm, ← fz]
  exact (heq _ _ ((TorusExt.equiv_iff hB _ _).2
    ⟨q.y, (zero_add _).symm, (TorusExt.qk_nsmul hB q).trans (zero_add _).symm⟩)).symm
end GlobalTheory.ZH.LabelMap
