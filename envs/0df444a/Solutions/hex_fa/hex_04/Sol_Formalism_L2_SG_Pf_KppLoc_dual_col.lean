-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppLoc.dual_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:16:46.69834+00:00
-- url     : https://prove2.me/submissions/44283018-b287-40bd-bda3-e0487c1c87de

import Mathlib
import Definitions.hex_e9.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppFrameW
import Definitions.hex_5b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppIdx
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_6c.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppLoc
import Theorems.hex_62.hex_d6.Thm_Formalism_L2_SG_Pf_KppLoc_pair_left
import Theorems.hex_5f.hex_6b.Thm_Formalism_L2_SG_NormCut_fmat_mul
import Theorems.hex_05.hex_8a.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_fmat
import Theorems.hex_ba.hex_fc.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hhat_sub_left
import Theorems.hex_14.hex_14.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_mul
import Theorems.hex_3c.hex_36.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_fmat_one
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_d7.hex_1b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppLoc
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRedKerA Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.KppFrameW Formalism.L2.SG.Pf.KppIdx
variable {I : AutInst} {w : HeightOneSpectrum (𝓞 I.E)} {g : ℕ}
namespace Formalism.L2.SG.Pf.KppLoc
theorem _root_.solution (hg : (g : 𝓞 I.E) ∈ w.asIdeal) {x : I.Gf} {u v : VA I} (hv : v ∈ I.Lf) {S : Set (VA I)}
    (hS : ∀ s ∈ S, hhat I s v ∈ Wq I w) (hx : InMod I g S ((I.fmat x⁻¹ - 1) *ᵥ u)) :
    hhat I u (I.fmat x *ᵥ v) - hhat I u v ∈ Wq I w := by
  have h1 : hhat I u (I.fmat x *ᵥ v) = hhat I (I.fmat x⁻¹ *ᵥ u) v := by
    have := hhat_fmat I x (I.fmat x⁻¹ *ᵥ u) v
    rw [Matrix.mulVec_mulVec, ← fmat_mul, mul_inv_cancel, fmat_one, Matrix.one_mulVec] at this
    exact this
  have := pair_left hg hv hS hx
  rwa [Matrix.sub_mulVec, Matrix.one_mulVec, hhat_sub_left, ← h1] at this
end Formalism.L2.SG.Pf.KppLoc
