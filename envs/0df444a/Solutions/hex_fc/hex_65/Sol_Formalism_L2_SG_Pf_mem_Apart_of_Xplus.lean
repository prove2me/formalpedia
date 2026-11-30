-- Prove2me | solution 1 for Formalism.L2.SG.Pf.mem_Apart_of_Xplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:58:26.79243+00:00
-- url     : https://prove2.me/submissions/8d27fe1c-2ad3-4813-97e3-59b54a368224

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O
import Theorems.hex_68.hex_a2.Thm_Formalism_L2_SG_Pf_isotropicSpan_orthogonal_anisotropicVector
import Theorems.hex_a7.hex_1f.Thm_Formalism_L2_SG_Pf_X_le_orth_sat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} (hL : IsLift Λ F)
    (hF : IsFixedConv Λ g F) {l : S.V} (hl : l ∈ Λ) (hx : l ∈ Xsp F ⊔ Submodule.span E {F.fl.z}) :
    l ∈ Apart Λ F := by
  obtain ⟨x₀, hx₀, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hzo : F.fl.z ∈ orth S (Xsp F) := isotropicSpan_orthogonal_anisotropicVector F
  have hc₀ : c₀ • F.fl.z ∈ Lsub Λ F := by
    refine ⟨?_, Submodule.smul_mem _ _ hzo⟩
    have : c₀ • F.fl.z = (x₀ + c₀ • F.fl.z) + (-x₀) := by abel
    rw [this]
    refine Submodule.add_mem_sup ⟨hl, ?_⟩ (Submodule.neg_mem _ hx₀)
    exact Submodule.add_mem _ (X_le_orth_sat F hx₀) (Submodule.smul_mem _ _ hzo)
  obtain ⟨o, ho⟩ := hF.2 c₀ hc₀
  have hx₀Λ : x₀ ∈ Λ := by
    have : x₀ = (x₀ + c₀ • F.fl.z) - o • F.fl.z := by rw [smul_O, ho]; abel
    rw [this]
    exact Λ.sub_mem hl (Λ.smul_mem o hL.1)
  refine Submodule.add_mem_sup ⟨hx₀Λ, hx₀⟩ ?_
  rw [← ho, ← smul_O, hL.2.symm]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
end Formalism.L2.SG.Pf
