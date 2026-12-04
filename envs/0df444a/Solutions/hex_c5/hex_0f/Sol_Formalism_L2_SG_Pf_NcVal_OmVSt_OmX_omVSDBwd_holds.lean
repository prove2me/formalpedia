-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.omVSDBwd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:08:18.626625+00:00
-- url     : https://prove2.me/submissions/e07bf420-ebfc-4025-8664-ccaf37082024

import Mathlib
import Definitions.hex_70.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OneMemOev
import Definitions.hex_4a.hex_c9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVSDBwdHolds
import Theorems.hex_c3.hex_9c.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_unit_of_notMem
import Theorems.hex_c3.hex_f8.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_hR_sub_right
import Theorems.hex_93.hex_ec.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_locGlob
import Theorems.hex_7a.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_cube
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_6e.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_D2_unit_of_notMem
import Theorems.hex_c8.hex_0e.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_hR_ratTup
import Theorems.hex_d4.hex_29.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVSD_fwd
import Theorems.hex_8b.hex_4a.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_alg_alg
import Theorems.hex_2f.hex_0d.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
theorem _root_.solution : OmVSDBwd X := by
  intro v y hy
  obtain ⟨M, hM, hcube⟩ := cube X v
  choose e w hw he using fun j => approx v M hM (y j)
  have hd : y - ratV (F := X.B.I.F) (Fv X.B.I.F v) e ∈ latLoc (E := X.B.I.E) v (abelian₂ X) := by
    have : y - ratV (F := X.B.I.F) (Fv X.B.I.F v) e = (M : Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) • w :=
      funext fun j => he j
    rw [this]; exact hcube w hw
  have hpair : ∀ l ∈ X.B.I.L, inclR (F := X.B.I.F) (Fv X.B.I.F v)
      (Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J l e) ∈ OEv (E := X.B.I.E) v := by
    intro l hl
    have h1 : inclR (F := X.B.I.F) (Fv X.B.I.F v) (Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J l e) =
        hR (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J (ratV (F := X.B.I.F) (Fv X.B.I.F v) l)
          (ratV (F := X.B.I.F) (Fv X.B.I.F v) e) :=
      (hR_ratTup (Fv X.B.I.F v) X.B.I.cm.sig X.B.I.J ![l, e] 0 1).symm
    rw [h1]
    have hl' : ratV (F := X.B.I.F) (Fv X.B.I.F v) l ∈ latLoc (E := X.B.I.E) v (abelian₂ X) :=
      Submodule.subset_span ⟨l, hl, rfl⟩
    have e2 : ratV (F := X.B.I.F) (Fv X.B.I.F v) e = y - (y - ratV (F := X.B.I.F) (Fv X.B.I.F v) e) := by abel
    rw [e2, hR_sub_right]
    exact Submodule.sub_mem _ (hy _ hl') (omVSD_fwd X v hl' hd)
  obtain ⟨s, hs, hsL⟩ := locGlob X v e hpair
  have hre : ratV (F := X.B.I.F) (Fv X.B.I.F v) e ∈ latLoc (E := X.B.I.E) v (abelian₂ X) := by
    obtain ⟨hinv, hne⟩ := unit_of_notMem v s hs
    have hm : ratV (F := X.B.I.F) (Fv X.B.I.F v) (algebraMap X.B.I.F X.B.I.E (s : X.B.I.F) • e) ∈
        latLoc (E := X.B.I.E) v (abelian₂ X) := Submodule.subset_span ⟨_, hsL, rfl⟩
    have heq : ratV (F := X.B.I.F) (Fv X.B.I.F v) e =
        (⟨(algebraMap X.B.I.F (Fv X.B.I.F v) (s : X.B.I.F))⁻¹, hinv⟩ : v.adicCompletionIntegers X.B.I.F) •
          ratV (F := X.B.I.F) (Fv X.B.I.F v) (algebraMap X.B.I.F X.B.I.E (s : X.B.I.F) • e) := by
      funext j
      show inclR (F := X.B.I.F) (Fv X.B.I.F v) (e j) = (algebraMap X.B.I.F (Fv X.B.I.F v) (s : X.B.I.F))⁻¹ •
        inclR (F := X.B.I.F) (Fv X.B.I.F v) (algebraMap X.B.I.F X.B.I.E (s : X.B.I.F) * e j)
      rw [map_mul, ← alg_alg, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [heq]; exact Submodule.smul_mem _ _ hm
  have e3 : y = (y - ratV (F := X.B.I.F) (Fv X.B.I.F v) e) + ratV (F := X.B.I.F) (Fv X.B.I.F v) e := by abel
  rw [e3]; exact Submodule.add_mem _ hd hre
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
