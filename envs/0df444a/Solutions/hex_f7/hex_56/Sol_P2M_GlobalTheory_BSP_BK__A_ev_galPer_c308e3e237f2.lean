-- Prove2me | solution 1 for P2M_GlobalTheory_BSP_BK__A_ev_galPer_c308e3e237f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:05.199417+00:00
-- url     : https://prove2.me/submissions/ab1067ce-61b9-4fe8-b4dc-5259fe82dacc

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_91.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBoundsStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ac.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsGaloisActionEq
import Theorems.hex_28.hex_0a.Thm_GlobalTheory_BSP_ringHom_ext_of_sep_galPer
import Theorems.hex_b0.hex_7d.Thm_GlobalTheory_BSP_BK_ev_sep_galPer
import Theorems.hex_1b.hex_c8.Thm_GlobalTheory_RingIface_sigA_teich
import Theorems.hex_14.hex_bb.Thm_TeichmullerAction_Bridge_sigA_teich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
open GlobalTheory.BSP.BK
variable (bk : BK K)
namespace GlobalTheory.BSP.BK
theorem _root_.solution {g : ↥(GK K)} (hg : bk.FixFlat g) (a : bk.S) : Per.σA (g : GQ l) (bk.ev a) = bk.ev a := by
  have hg' : Per.σF (g : GQ l) bk.flat = bk.flat := hg
  have hX : ((Per.σA (g : GQ l)).comp bk.ev) X = bk.ev X := by
    show Per.σA _ (bk.ev X) = bk.ev X
    rw [bk.ev_X, GlobalTheory.RingIface.sigA_teich, hg']
  have h := ringHom_ext_of_sep_galPer (f := (Per.σA (g : GQ l)).comp bk.ev) (g := bk.ev)
    (fun w => by
      show Per.σA _ (bk.ev (C w)) = bk.ev (C w)
      rw [bk.ev_C, bk.gal_w]) hX
    (fun b hb => bk.ev_sep_galPer b fun n => by rw [← hX]; exact hb n)
  exact RingHom.congr_fun h a
end GlobalTheory.BSP.BK
