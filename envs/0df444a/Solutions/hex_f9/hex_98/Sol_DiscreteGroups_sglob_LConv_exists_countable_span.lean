-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.exists_countable_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:31:31.860715+00:00
-- url     : https://prove2.me/submissions/ecf25f72-c506-4b1f-8a88-1662e3e5244a

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_eb.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepM
import Theorems.hex_db.hex_2d.Thm_DiscreteGroups_sglob_LConv_exists_fix_congruence
import Theorems.hex_a8.hex_e6.Thm_DiscreteGroups_sglob_LConv_mem_span_delta_of_dense
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c0.hex_d7.Thm_GlobalTheory_LocGL_secondCountableTopology_GL
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open GroundTheory.Automorphic.GLnLocal (congruenceSubgroup isOpen_congruenceSubgroup isCompact_congruenceSubgroup)
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (ψ : AddChar k Circle)
variable {ψ}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution : ∃ s : Set (WT (m := m) ψ), s.Countable ∧ Submodule.span ℂ s = ⊤ := by
  have : SecondCountableTopology (GL (Fin m) k) := GlobalTheory.LocGL.secondCountableTopology_GL k _
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (GL (Fin m) k)
  refine ⟨⋃ r : ℕ, (fun g => rhoW ψ g⁻¹ (delta ψ ((congruenceSubgroup k m r).map (MulAut.conj g).toMonoidHom))) '' D,
    Set.countable_iUnion fun r => hDc.image _, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨r, hr⟩ := exists_fix_congruence x
  refine Submodule.span_mono ?_ (mem_span_delta_of_dense (isOpen_congruenceSubgroup k m r)
    (isCompact_congruenceSubgroup k m r) hDd x hr)
  rintro _ ⟨g, hg, -, rfl⟩
  exact Set.mem_iUnion.2 ⟨r, g, hg, rfl⟩
end DiscreteGroups.sglob.LConv
