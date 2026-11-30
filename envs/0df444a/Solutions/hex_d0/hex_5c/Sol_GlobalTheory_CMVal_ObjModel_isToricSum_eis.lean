-- Prove2me | solution 1 for GlobalTheory.CMVal.ObjModel.isToricSum_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:51:12.314423+00:00
-- url     : https://prove2.me/submissions/e23ce989-3c5b-4c78-be11-0608377d611c

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_f2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfVal
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasSumZeroOfTwoLe
import Theorems.hex_f9.hex_04.Thm_GlobalTheory_CMVal_ObjModel_isToricSum_int
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ObjModel
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} [Fintype I]
namespace GlobalTheory.CMVal.ObjModel
theorem _root_.solution : ∃ φ : Eis →+* ℂ, IsCMType (fun _ : Unit => φ) ∧
    ∀ χ : HChar Eis, IsToricSum (fun _ : Unit => φ) 1 (fun _ => 1) ⊤ χ 0 := by
  have h2 : Module.finrank ℚ Eis = 2 := by
    rw [IsCyclotomicExtension.finrank (n := 3) Eis (Polynomial.cyclotomic.irreducible_rat (by norm_num))]; rfl
  have hc : Fintype.card (InfinitePlace Eis) = 1 := by
    have := IsTotallyComplex.finrank Eis
    have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces Eis
    rw [IsTotallyComplex.nrRealPlaces_eq_zero] at h3
    omega
  obtain ⟨w, hw⟩ := Fintype.card_eq_one_iff.1 hc
  have hφ : IsCMType fun _ : Unit => w.embedding := fun σ =>
    ⟨(), (InfinitePlace.mk_eq_iff.1 (w.mk_embedding.trans (hw _).symm)).imp Eq.symm Eq.symm, fun _ _ => rfl⟩
  have hz := IsCyclotomicExtension.zeta_spec 3 ℚ Eis
  haveI := IsCyclotomicExtension.Rat.three_pid Eis
  refine ⟨_, hφ, isToricSum_int hφ h2 (hz.toInteger_isPrimitiveRoot.isUnit (by norm_num)).unit ?_⟩
  have h4 : IsPrimitiveRoot (w.embedding (IsCyclotomicExtension.zeta 3 ℚ Eis)) 3 := hz.map_of_injective w.embedding.injective
  intro h5
  exact absurd ((h4.pow_eq_one_iff_dvd _).1 h5) (by decide)
end GlobalTheory.CMVal.ObjModel
