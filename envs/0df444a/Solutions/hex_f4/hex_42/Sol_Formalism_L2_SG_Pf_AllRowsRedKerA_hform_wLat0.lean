-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsRedKerA.hform_wLat0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:25:23.727753+00:00
-- url     : https://prove2.me/submissions/2fa58f52-f0bd-4e16-a66c-d6f1609f6ea5

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Theorems.hex_c7.hex_3e.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_smul_left
import Theorems.hex_f9.hex_f8.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_add_left
import Theorems.hex_c0.hex_b7.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_zero_left
import Theorems.hex_5a.hex_72.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_sigO_coe
import Theorems.hex_28.hex_c1.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_sig_mem_wc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.AllRowsRedKerA
theorem _root_.solution {w : HeightOneSpectrum (𝓞 I.E)} {u : Fin I.n → I.E} (hu : u ∈ wLat0 I w) {v : Fin I.n → I.E}
    (hv : v ∈ I.L) : ∃ c ∈ (wc I w).asIdeal, Formalism.UG.hform (starRingEnd I.E) I.J u v = (c : I.E) := by
  have hv' := (I.L_dual v).1 hv
  unfold wLat0 at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, y, hy, rfl⟩ := hz
    obtain ⟨b, hb⟩ := hv' y hy
    refine ⟨sigO I a * b, Ideal.mul_mem_right _ _ (sig_mem_wc I ha), ?_⟩
    rw [hform_smul_left, ← hb]
    show _ = algebraMap (𝓞 I.E) I.E (sigO I a * b)
    rw [map_mul]
    exact congrArg₂ (· * ·) (sigO_coe I a).symm rfl
  | zero =>
    exact ⟨0, Ideal.zero_mem _, by rw [hform_zero_left]; exact (map_zero (algebraMap (𝓞 I.E) I.E)).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨c1, hc1, e1⟩ := hx
    obtain ⟨c2, hc2, e2⟩ := hy
    exact ⟨c1 + c2, Ideal.add_mem _ hc1 hc2, by
      rw [hform_add_left, e1, e2]; exact (map_add (algebraMap (𝓞 I.E) I.E) c1 c2).symm⟩
  | smul r x _ hx =>
    obtain ⟨c, hc, e⟩ := hx
    refine ⟨sigO I r * c, Ideal.mul_mem_left _ _ hc, ?_⟩
    rw [← algebraMap_smul I.E r x, hform_smul_left, e]
    show _ = algebraMap (𝓞 I.E) I.E (sigO I r * c)
    rw [map_mul]
    exact congrArg₂ (· * ·) (sigO_coe I r).symm rfl
end Formalism.L2.SG.Pf.AllRowsRedKerA
