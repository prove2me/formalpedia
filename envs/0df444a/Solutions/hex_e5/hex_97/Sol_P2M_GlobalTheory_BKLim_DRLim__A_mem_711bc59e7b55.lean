-- Prove2me | solution 1 for P2M_GlobalTheory_BKLim_DRLim__A_mem_711bc59e7b55
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:11:28.096697+00:00
-- url     : https://prove2.me/submissions/1be8daa3-7c4b-4821-bd2a-69bcc6c5233b

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_8c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBetaBoundedDenominatorsStatement
import Definitions.hex_78.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinQuotientEisensteinCompactnessStatement
import Definitions.hex_1f.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvLiftStatement
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_26.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinLatticeFrameCocyclesLinkedStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d0.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDROfLinks
import Theorems.hex_60.hex_1b.Thm_P2M_GlobalTheory_RingBasics____A_824f057020de
import Theorems.hex_68.hex_1d.Thm_P2M_ThetaFrobeniusA_Bridge_RingBasics____A_de3a67032ae3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.DRLim
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BKLim.DRLim
theorem _root_.solution (bk : BK K) (g : GQ l) (n M : ℕ) (a : Ainf l)
    (ha : a ∈ Ideal.span {(l : Ainf l) ^ n} ⊔ Ideal.span {bk.ev bk.E ^ M}) :
    Per.σA g a ∈ Ideal.span {(l : Ainf l) ^ n} ⊔ Ideal.span {bk.ev bk.E ^ M} := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  have hE : bk.ev bk.E ∣ Per.σA g (bk.ev bk.E) := by
    rw [← Ideal.mem_span_singleton, bk.span_ev, RingHom.mem_ker, GlobalTheory.RingBasics.θ_σA]
    have : Per.θ l (bk.ev bk.E) = 0 := by
      rw [← RingHom.mem_ker, ← bk.span_ev]; exact Ideal.mem_span_singleton_self _
    rw [this, map_zero]
  obtain ⟨w, hw⟩ := hE
  rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, hw, mul_pow]
  refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩)) (Ideal.mem_sup_right ?_)
  exact Ideal.mem_span_singleton.2 ⟨Per.σA g z * w ^ M, by ring⟩
end GlobalTheory.BKLim.DRLim
