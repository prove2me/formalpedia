-- Prove2me | solution 1 for GlobalTheory.Rigid.isSpherical_locProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:27.239949+00:00
-- url     : https://prove2.me/submissions/dba7a2c5-3013-419a-8f75-c80209dfcde0

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_81.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIsContr
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_79.hex_dc.Thm_GlobalTheory_ContrObj_tprod_ne_zero
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0c.hex_21.Thm_GlobalTheory_SatInd_exists_fixed_apply_one
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_b5.Thm_GlobalTheory_SmGL_SphCompletion_KO_completion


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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Rigid
namespace GlobalTheory.Rigid
theorem _root_.solution {E : Type} [Field E] [NumberField E] {c n : ℕ} {N : Fin c → ℕ} (h : ∑ i, N i = n)
    (w : HeightOneSpectrum (𝓞 E)) (σ : ∀ i, SmIrr (GL (Fin (N i)) (w.adicCompletion E)))
    (hs : ∀ i, GlobalTheory.LGrp.IsSpherical (σ i).ρ (GlobalTheory.LFun.KGL w (N i))) :
    GlobalTheory.LGrp.IsSpherical (GlobalTheory.UnitaryBC.locProd h w σ) (GlobalTheory.LFun.KGL w n) := by
  have hKO : ∀ m, GlobalTheory.LFun.KGL w m = KO (w.adicCompletion E) (Fin m) := fun m =>
    (GlobalTheory.SmGL.SphCompletion.KO_completion w m).symm
  choose v hv hv0 using fun i => (Submodule.ne_bot_iff _).1 (hs i)
  obtain ⟨f, hf, hf1⟩ := GlobalTheory.SatInd.exists_fixed_apply_one (k := w.adicCompletion E) (stdBlocks N h)
    (ρ := piTensor fun i => (σ i).ρ) (x := PiTensorProduct.tprod ℂ v) (fun g hg => by
      rw [piTensor_tprod]
      congr 1
      funext i
      exact GlobalTheory.LGrp.mem_fixed.1 (hv i) (g i) (by rw [hKO]; exact hg i))
  refine (Submodule.ne_bot_iff _).2 ⟨f, by rw [hKO]; exact hf, fun h0 => GlobalTheory.ContrObj.tprod_ne_zero v hv0 ?_⟩
  rw [← hf1, h0]
  rfl
end GlobalTheory.Rigid
