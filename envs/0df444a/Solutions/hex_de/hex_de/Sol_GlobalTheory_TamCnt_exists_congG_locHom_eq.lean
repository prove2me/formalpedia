-- Prove2me | solution 1 for GlobalTheory.TamCnt.exists_congG_locHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:58:26.774149+00:00
-- url     : https://prove2.me/submissions/65f3cdd3-7b95-4569-8656-41a10fea47d3

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_ad.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocHomVal
import Definitions.hex_21.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_EvalVOpen
import Definitions.hex_98.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCongruenceHomSurjective
import Theorems.hex_15.hex_1d.Thm_GlobalTheory_TamCnt_LocLift_det_secM
import Theorems.hex_a1.hex_15.Thm_GlobalTheory_TamCnt_LocLift_singleA_mul
import Theorems.hex_aa.hex_c2.Thm_GlobalTheory_TamCnt_LocLift_map_snd_secM
import Theorems.hex_a1.hex_c2.Thm_GlobalTheory_TamCnt_LocLift_map_eval_secM
import Theorems.hex_35.hex_34.Thm_GlobalTheory_TamCnt_LocLift_secM_sub_one_mem
import Theorems.hex_7f.hex_b8.Thm_GlobalTheory_TamCnt_LocLift_secM_mem
import Theorems.hex_fc.hex_d4.Thm_GlobalTheory_TamCnt_locHom_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
open GlobalTheory GlobalTheory.TamCnt
open MassDataLevelSSteps.EvalVW MassDataLevelSSteps.EvalVSpec LocLift
namespace GlobalTheory.TamCnt
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (Λ : Submodule (𝓞 E) (Fin M → E))
    (v : HeightOneSpectrum (𝓞 F)) (k : ℕ) (g : GL (Fin M) (Fv F v ⊗[F] E)) (hg : g ∈ locCong σ J Λ v k) :
    ∃ h ∈ congG σ J Λ v k, locHom σ J v h = g := by
  let h0 : HA (AF F) σ J := secHA σ J (singleA_mul v) (⟨g, hg.1⟩ : HR (Fv F v) σ J)
  have hdet : h0 ∈ SUAdelic σ J := by
    refine MonoidHom.mem_ker.2 (Units.ext ?_)
    exact det_secM (singleA_mul v) _ hg.2.1
  have hfin : finMat σ J h0 = secM (singleL v) (g : Matrix (Fin M) (Fin M) (Fv F v ⊗[F] E)) :=
    map_snd_secM v _
  refine ⟨⟨h0, hdet⟩, ⟨fun y => ⟨fun hy => ?_, fun hy => ?_⟩, ?_⟩, Units.ext ?_⟩
  · change finMat σ J h0 *ᵥ y ∈ _
    rw [hfin]
    exact secM_mem v _ _ (fun z hz => (hg.2.2.1 z).1 hz) y hy
  · change finMat σ J h0 *ᵥ y ∈ _ at hy
    rw [hfin] at hy
    have := secM_mem v _ _ (fun z hz => ((inv_mem hg : g⁻¹ ∈ locCong σ J Λ v k).2.2.1 z).1 hz) _ hy
    rwa [Matrix.mulVec_mulVec, ← secM_mul (singleL_mul v), Units.inv_mul, secM_one (singleL_mul v),
      Matrix.one_mulVec] at this
  · change ∀ y ∈ _, (finMat σ J h0 - 1) *ᵥ y ∈ _
    rw [hfin]
    exact secM_sub_one_mem v _ _ _ hg.2.2.2
  · rw [locHom_val]
    change (finMat σ J h0).map _ = _
    rw [hfin, map_eval_secM]
end GlobalTheory.TamCnt
