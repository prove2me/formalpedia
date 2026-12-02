-- Prove2me | Theorems.hex_31.hex_0e.Thm_GlobalTheory_AdForm_Model_rdS_left
-- name    : GlobalTheory.AdForm.Model.rdS_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:13:23.245878+00:00
-- url     : https://prove2.me/theorems/310e51f8-3d16-52ad-bc80-1f5dba3d5a6d
-- title:
--   Model: rd S left
-- statement:
--   The Model construction uses the rd S left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L116-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartNonempty.lean#L116-L138

import Mathlib
import Definitions.hex_a6.hex_93.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_MidChart
import Definitions.hex_89.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (θ : InfFam D) (V : HSp D) {n : ℕ} (hn : V.rank = n)
variable {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (S : StepLevel D.host.F D.host.E (sigD D) (V.gram.reindex (finCongr hn) (finCongr hn)) T f bad) {cl : Type}
  (yc : cl → UPts (sigD D) (V.gram.reindex (finCongr hn) (finCongr hn)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))

theorem GlobalTheory.AdForm.Model.rdS_left (hθ : IsInfFam θ) (hy : Function.Surjective (fun c => (Quotient.mk'' (yc c) : Cls S)))
    (Ψ) (hΨ : Ψ ∈ AdFun S (embT D)) (y : Frames (gramC _ (embT D))) (γ : GA D V) (hγ : γ ∈ GQ V) (g : GA D V) :
    rdS θ V hn S yc (fun c => Ψ (yc c)) y (γ * g) = rdS θ V hn S yc (fun c => Ψ (yc c)) y g := by sorry
