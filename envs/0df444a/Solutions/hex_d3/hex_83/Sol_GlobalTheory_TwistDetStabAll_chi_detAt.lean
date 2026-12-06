-- Prove2me | solution 1 for GlobalTheory.TwistDetStabAll.chi_detAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:51:37.876317+00:00
-- url     : https://prove2.me/submissions/6e74f71d-c1c8-49b7-a79a-a94437ebc00c

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_7f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterProductFormula
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinUnitIsDetRoot
import Definitions.hex_72.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrame
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemAt
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_25.hex_6b.Thm_GlobalTheory_StabDet_res_detAt
import Theorems.hex_49.hex_66.Thm_GlobalTheory_TwistDetStab_prod_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
open Formalism.IndefR.Links (PolF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.TwistDetStabAll
open Classical GlobalTheory.TwistDetStab
variable {D : D7}
namespace GlobalTheory.TwistDetStabAll
theorem _root_.solution {V : HSp D} {A : Type} [CommGroup A] (t : Twist D A) (ht : t.Good)
    {β : GL (Fin V.rank) (Lev.EAf D)} {κ : GA D V} (hst : Lev.finE V κ ∈ St β) (he : idem t.Q * idem t.Q = idem t.Q) :
    t.chi (GlobalTheory.VecInv.detAt (idem t.Q) he V κ) =
      ∏ PP ∈ t.Q, t.res PP (Matrix.GeneralLinearGroup.det (redFn β PP (Lev.finE V κ))) := by
  have hPi : ∀ P ∈ t.Q, idemAt P * idemAt P = idemAt P := fun P hP => (ht.split.isIdemAt hP).1.1
  have hsplit : GlobalTheory.VecInv.detAt (idem t.Q) he V κ =
      ∏ P ∈ t.Q.attach, GlobalTheory.VecInv.detAt (idemAt P.1) (hPi P.1 P.2) V κ := by
    ext
    rw [Units.coe_prod]
    show idem t.Q * (mt V κ).det + (1 - idem t.Q) = ∏ P ∈ t.Q.attach, (idemAt P.1 * (mt V κ).det + (1 - idemAt P.1))
    rw [Finset.prod_attach t.Q (fun P => idemAt P * (mt V κ).det + (1 - idemAt P)),
      prod_val _ ht.split t.Q (Finset.Subset.refl _)]
  rw [hsplit, map_prod,
    ← Finset.prod_attach t.Q (fun PP => t.res PP (Matrix.GeneralLinearGroup.det (redFn β PP (Lev.finE V κ))))]
  refine Finset.prod_congr rfl fun P _ => ?_
  refine ht.res P.1 P.2 _ ?_ (GlobalTheory.StabDet.toEAf_detAt_mem hst _ (hPi P.1 P.2)) _
    (GlobalTheory.StabDet.res_detAt hst _ (hPi P.1 P.2) P.1 (ht.split.isIdemAt P.2)).symm
  show (1 - idemAt P.1) * (idemAt P.1 * (mt V κ).det + (1 - idemAt P.1)) = 1 - idemAt P.1
  linear_combination (1 - (mt V κ).det) * hPi P.1 P.2
end GlobalTheory.TwistDetStabAll
