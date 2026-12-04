-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.exists_nM_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:17:34.817465+00:00
-- url     : https://prove2.me/submissions/302d1793-e758-4744-8687-c61d26e34a6b

import Definitions.hex_52.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellP
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_92.hex_14.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_NontrivialLocalCharacter_ExistsPsiVNeOne
import Definitions.hex_64.hex_13.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_MeasurePreservingOfAddEquiv
import Definitions.hex_76.hex_58.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_NhdsInv
import Definitions.hex_c1.hex_9d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalInvariantNeighborhoods_SmallSub
import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg
import Theorems.hex_2d.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_le_nM
import Theorems.hex_8d.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_le_iff
import Theorems.hex_28.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nA_sig
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (v : HeightOneSpectrum (𝓞 F))
variable {v}
variable {p q : ℕ}
variable {n : ℕ}
variable (v)
namespace PositivityTheory.SiegelWeilFormula.SwLocFin
theorem _root_.solution (σ : E →ₐ[F] E) (p q : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : Matrix (Fin p) (Fin q) (Fv F v ⊗[F] E),
    nM v (x.map (sigR (Fv F v) σ)) ≤ C * nM v x := by
  obtain ⟨C, hC0, hC⟩ := exists_nA_sig v σ
  refine ⟨C, hC0, fun x => ?_⟩
  show nM v (fun i j => (x.map (sigR (Fv F v) σ)) i j) ≤ _
  refine (nM_le_iff (mul_nonneg hC0 (nM_nonneg x))).2 fun i j => ?_
  exact (hC _).trans (mul_le_mul_of_nonneg_left (nA_le_nM x i j) hC0)
end PositivityTheory.SiegelWeilFormula.SwLocFin
