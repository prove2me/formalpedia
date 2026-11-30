-- Prove2me | solution 1 for PI.VolStabS.sdTestInf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:47:11.306312+00:00
-- url     : https://prove2.me/submissions/bdaae293-3e65-4cb8-9dbe-ff5497ca51a5

import Mathlib
import Definitions.hex_50.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdUniq
import Definitions.hex_5b.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensInfAll
import Definitions.hex_7b.hex_2a.Def_Lemmata_FunctionAtZero_FZero
import Definitions.hex_bf.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SdTestInf
import Theorems.hex_4c.hex_8b.Thm_P2M_PI_VolStabS_SdTestInfW_BR_add_right__5a5e5a0c043f
import Theorems.hex_79.hex_61.Thm_P2M_PI_VolStabS_SdTestInfW_pairHerm_add_right__9b120d7dc86e
import Theorems.hex_5e.hex_e0.Thm_PI_VolStabS_SdTestInfW_continuous_BR_left
import Theorems.hex_5c.hex_fb.Thm_PI_VolStabS_SdTestInfW_continuous_pairHerm_left
import Theorems.hex_87.hex_6a.Thm_P2M_PI_VolStabS_SdTestInfW_continuous_psiInf__e5e968d6f107
import Theorems.hex_e1.hex_31.Thm_PI_VolStabS_SdTestInfW_testEx_coord
import Theorems.hex_3d.hex_fa.Thm_PI_VolStabS_SdUniqW_BR_add
import Theorems.hex_44.hex_0d.Thm_PI_VolStabS_SdUniqW_continuous_BR_right
import Theorems.hex_26.hex_d4.Thm_PI_VolStabS_SdUniqW_continuous_pairHerm_right
import Theorems.hex_a4.hex_7e.Thm_PI_VolStabS_SdUniqW_pairHerm_add
import Theorems.hex_77.hex_af.Thm_PI_VolStabS_SdUniqW_psiInf_add
import Theorems.hex_bb.hex_80.Thm_PI_VolStabS_tensR_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open scoped TensorProduct
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PI.AdicCompletionValuation PI.VolFromSW SdUniqW SdTestInfW
namespace PI.VolStabS
theorem _root_.solution : SdTestInf := by
  intro F E _ _ _ _ _ σ hCM M J hJ h1 h2 a h3 h4 X0 hT hdet ψ hψ
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  obtain ⟨n, m, eV, eH, hV, hH⟩ := tensR_holds F E σ hCM M J hJ h1 h2 a h3 h4 X0 hT hdet
  have : SecondCountableTopology (HermR (Ainf F) σ a) :=
    have : SecondCountableTopology (Matrix (Fin a) (Fin a) (Ainf F ⊗[F] E)) :=
      inferInstanceAs (SecondCountableTopology (Fin a → Fin a → Ainf F ⊗[F] E))
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have hpc := continuous_psiInf' ψ hψ.1
  have hpn : ∀ r, ‖psiInf F ψ r‖ = 1 := fun r => hψ.2.1 _
  refine ⟨fun μ hμ => ?_, fun ν hν => ?_⟩
  · have := hμ.1
    exact testEx_coord μ _ eV hV (fun X X' Y => by rw [BR_add, psiInf_add])
      (fun X Y Y' => by rw [BR_add_right', psiInf_add]) (fun X Y => hpn _)
      (fun Y => hpc.comp (continuous_BR_left (Ainf F) σ J Y))
      (fun X => hpc.comp (continuous_BR_right (Ainf F) σ J X))
  · have := hν.1
    exact testEx_coord ν _ eH hH (fun S S' T => by rw [pairHerm_add, psiInf_add])
      (fun S T T' => by rw [pairHerm_add_right', psiInf_add]) (fun S T => hpn _)
      (fun T => hpc.comp (continuous_pairHerm_left (Ainf F) σ a T))
      (fun S => hpc.comp (continuous_pairHerm_right (Ainf F) σ a S))
end PI.VolStabS
