-- Prove2me | solution 2 for GlobalTheory.ThK.FrameGram.col_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:40:36.895526+00:00
-- url     : https://prove2.me/submissions/05730a4d-4bb8-4012-8e11-75ef9eba08df

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicBasisMatrixGram
import Theorems.hex_7c.hex_54.Thm_Formalism_L2_DIV_KerChain_col_eq
import Theorems.hex_1c.hex_ac.Thm_GlobalTheory_GramAdapted_col_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.FrameGram
theorem _root_.solution {E : Type} [Field E] {n m : ℕ} (ι : Matrix (Fin n) (Fin m) E) (a : Fin m) :
    (fun r => ι r a) = ι *ᵥ Pi.single a 1 := by
  first
  | exact (GlobalTheory.GramAdapted.col_eq ι a)
  | (intros; exact (GlobalTheory.GramAdapted.col_eq ι a))
  | (apply GlobalTheory.GramAdapted.col_eq <;> first | assumption | infer_instance)
