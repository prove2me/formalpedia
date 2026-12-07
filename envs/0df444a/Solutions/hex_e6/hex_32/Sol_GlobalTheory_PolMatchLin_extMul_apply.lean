-- Prove2me | solution 1 for GlobalTheory.PolMatchLin.extMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:42.31907+00:00
-- url     : https://prove2.me/submissions/91668d5f-eef2-4ca1-8e91-2b59cdd15eb3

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
namespace GlobalTheory.PolMatchLin
theorem _root_.solution {ι : Type} (M : ι → Type) [∀ v, AddCommGroup (M v)] [∀ v, Module ℂ (M v)]
    (S T : Finset ι) (h : S ⊆ T) (z : ∀ v, M v) (x : ∀ v : S, M v) :
    extMul M S T h z x = PiTensorProduct.tprod ℂ (fun v : T => if hv : (v : ι) ∈ S then x ⟨v, hv⟩ else z v) := by
  classical
  rfl
end GlobalTheory.PolMatchLin
