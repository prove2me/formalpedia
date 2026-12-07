-- Prove2me | solution 1 for GlobalTheory.Unf.FB.quasi_of_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:55:25.046374+00:00
-- url     : https://prove2.me/submissions/613c14e5-ef80-4b76-b2f2-e219c879804d

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_QuasiOfFam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {σ : ℕ}
variable {J : JacLev D (σ + 1)} {B : BesLev D σ} (s : StepFB ψ J B)
namespace GlobalTheory.Unf.FB
theorem _root_.solution {S L : HSp D} {Y : GA D S → WO S L → ℂ} (hY : IsQuasiFam ψ S L Y) (h : GA D S) : Quasi ψ S L (Y h) :=
  ⟨hY.quasi h, hY.cont.comp (Continuous.prodMk_right h)⟩
end GlobalTheory.Unf.FB
