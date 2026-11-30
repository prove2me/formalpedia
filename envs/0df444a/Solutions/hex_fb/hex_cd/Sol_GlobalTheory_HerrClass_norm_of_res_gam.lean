-- Prove2me | solution 1 for GlobalTheory.HerrClass.norm_of_res_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:39:40.618604+00:00
-- url     : https://prove2.me/submissions/7cc51dd3-9875-4c30-b089-8d60ed4bc6c5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_c0.hex_3d.Thm_GlobalTheory_HerrClass_v_le_iff
import Theorems.hex_5f.hex_0c.Thm_GlobalTheory_HerrClass_v_pow
import Theorems.hex_02.hex_24.Thm_GlobalTheory_HerrClass_norm_l_pow
import Theorems.hex_f4.hex_ed.Thm_GlobalTheory_HerrClass_chi_res
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {K LL : FinExt l}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
namespace GlobalTheory.HerrClass
theorem _root_.solution (g : ↥(GK K)) (hg : W.resΓ g = W.gam) :
    ‖(P.χQ g : ℚ_[l]) - 1‖ = (l : ℝ) ^ (-(W.s : ℤ)) := by
  have h := W.gam_gen
  rw [← hg, chi_res, ← v_pow P LL, ← map_one (algebraMap ℚ_[l] ↥LL.1), ← map_sub] at h
  rw [← norm_l_pow]
  exact le_antisymm ((v_le_iff P LL _ _).1 h.ge) ((v_le_iff P LL _ _).1 h.le)
end GlobalTheory.HerrClass
