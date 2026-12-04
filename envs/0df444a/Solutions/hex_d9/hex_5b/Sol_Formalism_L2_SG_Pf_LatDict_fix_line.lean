-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDict.fix_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:06:13.425577+00:00
-- url     : https://prove2.me/submissions/d17d7993-79d4-4e91-830c-0db4a095dd7f

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_39.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_crd_smul
import Theorems.hex_49.hex_6d.Thm_Formalism_L2_SG_Pf_crd_smul
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_6d.hex_56.Thm_Formalism_L2_SG_PoincareInHH_Cut_hfin_fix_inv
import Theorems.hex_8e.hex_06.Thm_Formalism_L2_SG_PoincareInHH_Cut_zR_mem_fix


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
open Formalism.MainNotions.S.Lat
namespace Formalism.L2.SG.Pf.LatDict
theorem _root_.solution (h : Hfin X u) (c : D.host.E) :
    Tm X u h *ᵥ incl X.B.I (X.crd (c • X.zu u)) = X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (X.crd (c • X.zu u)) := by
  show X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹) *ᵥ _ = _
  have hz := hfin_fix_inv X u h (X.zR u) (zR_mem_fix X u)
  rw [_root_.mul_inv_rev, fmat_mul, ← mulVec_mulVec, crd_smul, incl_smul, mulVec_smul,
    show X.crd (X.zu u) = X.zR u from rfl, hz]
end Formalism.L2.SG.Pf.LatDict
