-- Prove2me | solution 1 for GlobalTheory.GLp.ParInd.red_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:10:46.823914+00:00
-- url     : https://prove2.me/submissions/ea6a3ac2-9a6d-44ee-a76d-bd3e09e5f8f2

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_cc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionActionOnFixK1
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUpperMulInc
import Definitions.hex_e2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelUniqueOfIrreducibleStatement
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrincipalCongruenceFixedVectorsIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.ParInd
variable {g : ℕ} [Fact g.Prime] {a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.GLp.ParInd
theorem _root_.solution (n : ℕ) (k : GL (Fin n) ℤ_[g]) : (red g n k).val = k.val.map (PadicInt.toZMod (p := g)) := rfl
end GlobalTheory.GLp.ParInd
