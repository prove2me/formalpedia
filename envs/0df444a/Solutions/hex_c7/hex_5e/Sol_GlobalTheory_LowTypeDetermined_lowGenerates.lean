-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.lowGenerates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:53:46.372185+00:00
-- url     : https://prove2.me/submissions/c2fe1bc8-b91d-4eaf-ad48-8a3fcc7e43de

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Theorems.hex_b7.hex_5b.Thm_GlobalTheory_LowTypeDetermined_translate_mem
import Theorems.hex_86.hex_d7.Thm_GlobalTheory_LowTypeDetermined_isUnit_gram
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_LowTypeDetermined_conj_inv_mem
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_LowTypeDetermined_conj_conj
import Theorems.hex_fe.hex_1f.Thm_GlobalTheory_LowTypeDetermined_isURepOn_conj
import Theorems.hex_f5.hex_7f.Thm_GlobalTheory_LowTypeDetermined_eq_zero_of_translates
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_6f.hex_9f.Thm_GlobalTheory_LowTypeRestriction_lowT_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau) :
    GlobalTheory.Survey.SobolevContinuityLowGeneration.LowGenerates M τ := by
  intro ℓ hℓ h0 w
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 (lowT_ne_bot M τ)
  obtain ⟨_, -, hσ, hi, -⟩ := M.ds τ
  have hs : M.sm τ = smooth (gramAt D V τ) (M.rep τ) := Submodule.span_eq (smooth (gramAt D V τ) (M.rep τ))
  have hP := M.fr_unit τ
  have h := M.fr_gram τ
  have hu' : (u : M.H τ) ∈ smooth (gramAt D V τ) (M.rep τ) := hs ▸ u.2
  have hw' : (w : M.H τ) ∈ smooth (gramAt D V τ) (M.rep τ) := hs ▸ w.2
  refine eq_zero_of_translates hσ hi hP h hℓ hu' (fun e => hu0 (Subtype.ext e)) (fun g hg => ?_) hw'
  have hg' := conj_inv_mem hP h hg
  have e : M.rep τ ((M.fr τ)⁻¹ * g * M.fr τ) = M.σ τ g := congrArg (M.σ τ) (conj_conj hP g)
  have hm : M.rep τ ((M.fr τ)⁻¹ * g * M.fr τ) u ∈ M.sm τ :=
    hs.ge (translate_mem (isUnit_gram hP h) (isURepOn_conj hσ hP h) hg' hu')
  rw [← e]
  exact h0 u hu _ hg' ⟨_, hm⟩ rfl
end GlobalTheory.LowTypeDetermined
