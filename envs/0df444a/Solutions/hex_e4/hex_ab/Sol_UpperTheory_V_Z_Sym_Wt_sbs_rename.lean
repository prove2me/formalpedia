-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Wt.sbs_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:12:05.199127+00:00
-- url     : https://prove2.me/submissions/c9da16b7-8c60-4dd3-87f7-c66321ea1cc9

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt
variable {K : Type} [Fintype K] {d : ℕ}
omit [Fintype K]
namespace UpperTheory.V.Z.Sym.Wt
theorem _root_.solution (g : K → GL (Fin d) ℂ) (k : K) (P : MvPolynomial (Unit × Fin d) ℂ) :
    sbs g (rename (inB k) P) = rename (inB k) (sbs (fun _ : Unit => g k) P) := by
  have h : (sbs g).comp (rename (inB k)) =
      (rename (inB k)).comp (sbs fun _ : Unit => g k) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨⟨⟩, i⟩
    simp [sbs, inB, map_sum]
  exact congrArg (fun φ => φ P) h
end UpperTheory.V.Z.Sym.Wt
