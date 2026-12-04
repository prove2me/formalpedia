-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.mem_latOf_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:14:22.62216+00:00
-- url     : https://prove2.me/submissions/a1c892c3-b9ce-4b13-92d8-c333b56c6e0a

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_6b.hex_a7.Thm_Formalism_L2_SG_Pf_LatDict_fix_sub_prA
import Theorems.hex_b2.hex_29.Thm_Formalism_L2_SG_Pf_LatDict_prA_comm
import Theorems.hex_e3.hex_f6.Thm_Formalism_L2_SG_Pf_LatDict_Tm_fix_e
import Theorems.hex_f3.hex_82.Thm_Formalism_L2_SG_Pf_LatDict_Tm_fix_f
import Theorems.hex_ca.hex_1b.Thm_Formalism_L2_SG_Pf_LatDict_mem_latOf
import Theorems.hex_dc.hex_74.Thm_Formalism_L2_SG_Pf_LatDict_crd_prV
import Theorems.hex_a8.hex_45.Thm_Formalism_L2_SG_Pf_LatDict_crd_sub_prV
import Theorems.hex_0a.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_mem_base_lattice_of_adelic
import Theorems.hex_42.hex_32.Thm_Formalism_L2_SG_Pf_LatDict_adelic_mem_of_base_lattice
import Theorems.hex_8b.hex_7e.Thm_Formalism_DoubleCosetMeasures_P_mem_latOf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.LatDict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution (h : Hfin X u) (y : (VS D).V) :
    y ∈ latOf X u h ↔ y - prV X y ∈ (VS D).L0 ∧ prV X y ∈ latOf X u h := by
  have hc1 : incl X.B.I (X.crd (prV X y)) = prA X (incl X.B.I (X.crd y)) := by
    rw [crd_prV, prA_incl]
  have hc2 : incl X.B.I (X.crd (y - prV X y)) =
      incl X.B.I (X.crd y) - prA X (incl X.B.I (X.crd y)) := by
    rw [crd_sub_prV, incl_sub, prA_incl]
  have hfix : Tm X u h *ᵥ (incl X.B.I (X.crd y) - prA X (incl X.B.I (X.crd y))) =
      incl X.B.I (X.crd y) - prA X (incl X.B.I (X.crd y)) :=
    fix_sub_prA X _ (Tm_fix_e X u h) (Tm_fix_f X u h) _
  have hcomm : prA X (Tm X u h *ᵥ incl X.B.I (X.crd y)) = Tm X u h *ᵥ prA X (incl X.B.I (X.crd y)) :=
    prA_comm X _ (Tm_fix_e X u h) (Tm_fix_f X u h) _
  rw [mem_latOf, mem_latOf, hc1]
  constructor
  · intro hy
    have h2 : Tm X u h *ᵥ prA X (incl X.B.I (X.crd y)) ∈ X.B.I.Lf := hcomm ▸ prA_Lf X _ hy
    refine ⟨mem_base_lattice_of_adelic X ?_, h2⟩
    rw [hc2, ← hfix, mulVec_sub]
    exact sub_mem hy h2
  · rintro ⟨h1, h2⟩
    have h1' := adelic_mem_of_base_lattice X h1
    rw [hc2, ← hfix] at h1'
    have e : Tm X u h *ᵥ incl X.B.I (X.crd y) =
        Tm X u h *ᵥ (incl X.B.I (X.crd y) - prA X (incl X.B.I (X.crd y))) +
          Tm X u h *ᵥ prA X (incl X.B.I (X.crd y)) := by
      rw [← mulVec_add, sub_add_cancel]
    rw [e]
    exact add_mem h1' h2
end Formalism.L2.SG.Pf.LatDict
