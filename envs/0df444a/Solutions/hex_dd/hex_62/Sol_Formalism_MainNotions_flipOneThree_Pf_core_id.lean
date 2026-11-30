-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.core_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:32:05.007249+00:00
-- url     : https://prove2.me/submissions/fa8cae61-4d31-4c4e-972e-426024d7427d

import Definitions.hex_ec.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudADef
import Definitions.hex_17.hex_50.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIso
import Definitions.hex_15.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsTwoWeightIff
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_be.hex_cf.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDrowLemmas
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_de.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_MemInvariantSectionsIffIntegral
import Theorems.hex_a9.hex_d4.Thm_Formalism_MainNotions_flipOneThree_Pf_rowAct_rowAct
import Theorems.hex_bf.hex_1a.Thm_Formalism_MainNotions_flipOneThree_Pf_rowAct_inv_cancel
import Theorems.hex_ee.hex_f3.Thm_Formalism_MainNotions_flipOneThree_Pf_rowAct_D
import Theorems.hex_4c.hex_db.Thm_Formalism_MainNotions_flipOneThree_Pf_det_lb_D
import Theorems.hex_56.hex_5c.Thm_Formalism_MainNotions_flipOneThree_Pf_scal_id
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
variable {O K : Type} [CommRing O] [Field K] [Algebra O K]
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {k : ℕ} (g : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (hg : IsUnit g.det) (c : K) (hc : c ≠ 0) (r n : ℕ)
    (x0 : MvPolynomial (Fin (k + 1) × Fin (k + 1)) K) (hR : Row0 x0 (n + r)) :
    (g * lb_D (k + 1) 1 c).det ^ (-(r : ℤ)) •
      rowAct K (g * lb_D (k + 1) 1 c) (c ^ n • (g.det ^ r • rowAct K g⁻¹ x0)) = x0 := by
  have hd : g.det ≠ 0 := hg.ne_zero
  rw [map_smul, map_smul, ← rowAct_rowAct (lb_D (k + 1) 1 c) g, rowAct_inv_cancel g hg, rowAct_D c x0 (n + r) hR,
    smul_smul, smul_smul, smul_smul]
  convert one_smul K x0 using 2
  rw [Matrix.det_mul, det_lb_D, ← scal_id g.det c hd hc r n]
end Formalism.MainNotions.flipOneThree.Pf
