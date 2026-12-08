-- Prove2me | solution 3 for GlobalTheory.PolMatchLin.extMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:59:03.547991+00:00
-- url     : https://prove2.me/submissions/6018ac6f-3467-4f69-993a-7876b2bfad2e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.PolMatchLin
open Classical
theorem solution {ι : Type} (M : ι → Type) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (S T : Finset ι) (h : S ⊆ T) (z : ∀ v, M v) (x : ∀ v : S, M v) :
    extMul M S T h z x = PiTensorProduct.tprod ℂ (fun v : T => if hv : (v : ι) ∈ S then x ⟨v, hv⟩ else z v) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
