-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.finrank_MtP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T19:48:22.810881+00:00
-- url     : https://prove2.me/submissions/7a8d5665-ff4d-4459-96a3-2a4ab8217317

import Mathlib
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RightTranslationActionApply
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Theorems.hex_15.hex_3a.Thm_GlobalTheory_Mem_Col2_finrank_cForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (P : LevFam X.E X.K R.r Pr.vGs) (σ : X.K →+* ℂ)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hX : X.Ok) : Module.finrank ℂ (MtP W Ch sel mu P σ) = Module.finrank X.K (MtildeV W Ch sel mu P) :=
  finrank_cForms σ W.sgTrue _ _ hX
end GlobalTheory.Mem.Col2
