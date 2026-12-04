-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.isLiftFr_forgetFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:09:58.058939+00:00
-- url     : https://prove2.me/submissions/ebd83f28-3df2-4fff-a060-abb821f5ac81

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_e9.hex_92.Thm_GlobalTheory_Mem_Col2_frBe_apply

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (p : DecoF E n ST SG Q) (w : uSG SG Q) (h : w.1 ∉ SG) :
    IsLiftFr (forgetFr p).1 w (p.fr (rightOf w h)) :=
  ⟨p.2 (rightOf w h), fun _ hx => (congrFun (forgetDeco_be_of_not p w h) _).trans (frBe_apply _ hx)⟩
end GlobalTheory.Mem.Col2
