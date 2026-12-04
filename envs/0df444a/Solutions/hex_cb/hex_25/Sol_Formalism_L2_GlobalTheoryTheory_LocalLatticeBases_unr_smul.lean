-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.unr_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:48:28.407595+00:00
-- url     : https://prove2.me/submissions/bff3ba19-a089-4c84-80e0-402d169aea4a

import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_81.hex_c8.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocW
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Theorems.hex_c3.hex_d8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_unramified_algebraic_weights
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (A : AtTTied u) (v : (D.mem u).A.vT) :
    ∃ s : 𝓞 D.host.E, s ∉ A.Pv v ∧ ∀ {W : Type} [AddCommGroup W] [Module (𝓞 D.host.E) W]
      (M : Submodule (𝓞 D.host.E) W), ∀ x ∈ A.Pv v • M,
        ∃ y ∈ M, s • x = (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y := by
  obtain ⟨s, hs, h⟩ := unramified_algebraic_weights A v
  refine ⟨s, hs, fun {W} _ _ M x hx => ?_⟩
  refine Submodule.smul_induction_on (p := fun x => ∃ y ∈ M, s • x = (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • y) hx
    (fun p hp m hm => ?_) (fun x1 x2 h1 h2 => ?_)
  · obtain ⟨z, hz⟩ := h p hp
    exact ⟨z • m, M.smul_mem z hm, by rw [smul_smul, smul_smul, mul_comm s p, hz, mul_comm z]⟩
  · obtain ⟨a, ha, ea⟩ := h1
    obtain ⟨b, hb, eb⟩ := h2
    exact ⟨a + b, M.add_mem ha hb, by rw [smul_add, ea, eb, smul_add]⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
