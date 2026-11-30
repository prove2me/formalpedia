-- Prove2me | solution 1 for PI.VolSemiDirect.W.Md.wMod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:32:21.769156+00:00
-- url     : https://prove2.me/submissions/eb562596-6f19-4e74-ab02-9323fe51ca25

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_e3.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CjDefs
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_70.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_CoordW
import Theorems.hex_0c.hex_96.Thm_PI_VolSemiDirect_W_Md_map_eq_of_sum
import Theorems.hex_68.hex_75.Thm_Formalism_L2_SG_Sub_mem_stabT
import Theorems.hex_c3.hex_53.Thm_PI_VolSemiDirect_W_Lc_tensor_adele_topology_holds
import Theorems.hex_7b.hex_c5.Thm_PI_VolSemiDirect_W_PG_Dat_pU_apply
import Theorems.hex_92.hex_a7.Thm_PI_VolSemiDirect_W_PG_Dat_pX_apply
import Theorems.hex_42.hex_04.Thm_PI_VolSemiDirect_W_PG_Dat_pXv_apply
import Theorems.hex_29.hex_e6.Thm_PI_VolSemiDirect_W_PG_Dat_pz_apply
import Theorems.hex_12.hex_ed.Thm_PI_VolSemiDirect_W_heisenberg_le_stabilizer
import Theorems.hex_05.hex_cd.Thm_PI_VolSemiDirect_W_sigma_invol
import Theorems.hex_c5.hex_fd.Thm_PI_VolSemiDirect_W_stabilizer_fixes_frame_vector
import Theorems.hex_8b.hex_02.Thm_PI_VolStabSW_sigma_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct
namespace PI.VolSemiDirect.W.Md
theorem _root_.solution (hV : Cj.VMod) : WMod := by
  intro F E _ _ _ _ _ σ hCM M J hJ r P T _ hP h hh μ hμ
  obtain ⟨t1, t2, t3, t4⟩ := Lc.tensor_adele_topology_holds F E
  have := t1
  have := t2
  have := t3
  have := t4
  have : BorelSpace (AF F ⊗[F] E) := ⟨rfl⟩
  let D := datR (AF F) σ J P T
  have H : D.Hyp := datR_hyp (sigma_invol hCM) hJ hP
  have hS := heisenberg_le_stabilizer (AF F) σ J P hh
  have he : ∀ a, lin (AF F) σ J h (D.e a) = D.e a := fun a => stabilizer_fixes_frame_vector (AF F) σ J P hS a
  have hf : ∀ a, lin (AF F) σ J h (D.f a) = D.f a := fun a => by
    have h0 := hh
    rw [Hsub, mem_stabT] at h0
    have h1 := h0 (Fin.natAdd (r + 1) a)
    rwa [tupH_f] at h1
  have hz : lin (AF F) σ J h D.z = D.z := stabilizer_fixes_normal_vector hS
  refine map_eq_of_sum D H (Wsub (AF F) σ J P) (fun w => Iff.rfl) (lin (AF F) σ J h) ?_
    (fun ν hν => hV F E σ hCM M J hJ h ν hν) (actW hh) (fun w => rfl) μ hμ
  intro v
  rw [PG.Dat.pU_apply, PG.Dat.pX_apply, PG.Dat.pXv_apply, PG.Dat.pz_apply]
  simp only [map_add, map_sum, map_smul, he, hf, hz]
end PI.VolSemiDirect.W.Md
