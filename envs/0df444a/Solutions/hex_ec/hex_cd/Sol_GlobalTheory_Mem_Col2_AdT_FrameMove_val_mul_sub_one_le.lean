-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.AdT.FrameMove.val_mul_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:04:27.593008+00:00
-- url     : https://prove2.me/submissions/6ef5a025-d6af-4467-be83-33ad4aac90d4

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulSubOneLeOfValuation
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_0f.hex_b2.Thm_GlobalTheory_MulSubOneValuation_mul_sub_one_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.FrameMove
open GlobalTheory.Mem.Col2.LevFun GlobalTheory.Mem.Col2.Splice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.AdT.FrameMove
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {n N : ℕ} {A B : Matrix (Fin n) (Fin n) (P.adicCompletion E)}
    (hA : ∀ r s, Valued.v (A r s - (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) r s) ≤ WithZero.exp (-(N : ℤ)))
    (hB : ∀ r s, Valued.v (B r s - (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) r s) ≤ WithZero.exp (-(N : ℤ)))
    (r s : Fin n) :
    Valued.v ((A * B) r s - (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) r s) ≤ WithZero.exp (-(N : ℤ)) := by
  first
  | exact @_root_.GlobalTheory.MulSubOneValuation.mul_sub_one_le
  | exact _root_.GlobalTheory.MulSubOneValuation.mul_sub_one_le
  | (apply _root_.GlobalTheory.MulSubOneValuation.mul_sub_one_le <;> assumption)
  | (intros; apply _root_.GlobalTheory.MulSubOneValuation.mul_sub_one_le <;> assumption)
  | (intros; apply @_root_.GlobalTheory.MulSubOneValuation.mul_sub_one_le <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.MulSubOneValuation.mul_sub_one_le ..)
end GlobalTheory.Mem.Col2.AdT.FrameMove
