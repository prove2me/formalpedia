-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.card_stabilizer_forgetFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:04:10.655531+00:00
-- url     : https://prove2.me/submissions/8a12200c-0a85-46c1-bdaf-795f9e55ad60

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_2a.hex_d6.Thm_GlobalTheory_Mem_Col2_forgetFr_frm_smul
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_Mem_Col2_exists_redFG_smul
import Theorems.hex_8f.hex_79.Thm_GlobalTheory_Mem_Col2_eq_of_redFG_eq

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
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevFam X.E X.K n Q)
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (hd : Disjoint SG Q) (p : DecoF X.E n ST SG Q) :
    Nat.card (MulAction.stabilizer (FrmG Λ (levRedFam Θ)) p) =
      Nat.card (MulAction.stabilizer (FormG (Λ.glue Θ).inv) (forgetFr p)) := by
  refine Nat.card_eq_of_bijective (fun g => ⟨redFG Λ Θ g.1, ?_⟩) ⟨fun a b h => ?_, fun a => ?_⟩
  · rw [MulAction.mem_stabilizer_iff, ← forgetFr_frm_smul, g.2]
  · exact Subtype.ext (eq_of_redFG_eq Λ Θ (a.2.trans b.2.symm) (congrArg Subtype.val h))
  · obtain ⟨g, h1, h2⟩ := exists_redFG_smul Λ Θ hd a.1 p p a.2
    exact ⟨⟨g, h2⟩, Subtype.ext h1⟩
end GlobalTheory.Mem.Col2
