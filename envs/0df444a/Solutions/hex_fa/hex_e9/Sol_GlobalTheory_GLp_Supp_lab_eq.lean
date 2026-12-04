-- Prove2me | solution 1 for GlobalTheory.GLp.Supp.lab_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:11.448584+00:00
-- url     : https://prove2.me/submissions/828daf34-c14e-4244-80eb-56c84181c757

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_b4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIrrCharactersAndFinsumCentralIdempotentsEqStatement
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLaws
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Theorems.hex_d8.hex_d0.Thm_GlobalTheory_T_label_unique_of_irreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Supp
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders TensorProduct GlobalTheory.GLq.Opp MonoidAlgebra
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLp.Supp
theorem _root_.solution (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) {ρ : GLRep g} (hρ : IsIrrRep ρ.2.ρ)
    {f : (ZMod g)[X]} (hf : HasLab L ρ.2.ρ f) : lab L ρ = f :=
  GlobalTheory.T.label_unique_of_irreducible g L h5 hG _ _ _ hρ _ _ (Classical.epsilon_spec ⟨f, hf⟩) hf
end GlobalTheory.GLp.Supp
