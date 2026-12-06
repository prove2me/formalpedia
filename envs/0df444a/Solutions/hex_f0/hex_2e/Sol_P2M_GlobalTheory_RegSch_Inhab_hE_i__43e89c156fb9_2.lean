-- Prove2me | solution 2 for P2M_GlobalTheory_RegSch_Inhab_hE_i__43e89c156fb9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:10.300506+00:00
-- url     : https://prove2.me/submissions/8daba77c-f4e8-4018-879c-a67430a0033f

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_RegSch_Inhab_hE_eq
import Theorems.hex_57.hex_ce.Thm_GlobalTheory_RegSch_Inhab_hE_mulVec
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_Theta_gram_det_ne
import Theorems.hex_e1.hex_e7.Thm_GlobalTheory_AutFunCounterexample_gram_det_ne
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_21.hex_3b.Thm_GlobalTheory_SmoothAutCheck_gram_det_ne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}
namespace GlobalTheory.RegSch.Inhab
theorem _root_.solution (x : Fin T'.rank → D.host.E) (y : Fin T.rank → D.host.E) :
    hE D.sp.cm.sig T.gram (d.i₀ *ᵥ x) y = hE D.sp.cm.sig T'.gram x (d.q0 *ᵥ y) := by
  rw [hE_mulVec, hE_eq, Matrix.mulVec_mulVec, HypDec.q0,
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 (AutFunCounterexample.gram_det_ne T'))]
end GlobalTheory.RegSch.Inhab
