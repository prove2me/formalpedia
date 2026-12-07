-- Prove2me | solution 2 for GlobalTheory.SymBridge.PsiStep.locChar_one_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:21:50.789514+00:00
-- url     : https://prove2.me/submissions/98378459-a98a-469a-9215-8e01ca2d549a

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiDatumAgreeColumnDatumAtTypePrime
import Theorems.hex_aa.hex_e1.Thm_P2M_GlobalTheory_SymBridge_PsiStep_reduction_one__b6a56d0dafeb
import Theorems.hex_4c.hex_74.Thm_P2M_GlobalTheory_SymBridge_PsiStep_valuation_one__6b865a10df6d
import Theorems.hex_1b.hex_00.Thm_P2M_GlobalTheory_SymBridge_PhiAgreeProof_reduction_one__3ef8d164658a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymBridge GlobalTheory.SymBridge.PsiStep
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
namespace GlobalTheory.SymBridge.PsiStep
theorem _root_.solution {K : Type} [Field K] (cq : K) (χ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) :
    LocE.locChar (qOf P) cq χ (1 : E) ≠ 0 := by
  unfold LocE.locChar
  rw [valuation_one₂, zpow_zero, zpow_zero, one_mul, div_one]
  unfold LocE.unitV
  rw [dif_pos (by rw [reduction_one']; exact isUnit_one)]
  exact Units.ne_zero _
end GlobalTheory.SymBridge.PsiStep
