-- Prove2me | solution 1 for GlobalTheory.HeckeSplitGen.heckeChar_eq_one_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:39:02.911951+00:00
-- url     : https://prove2.me/submissions/ab96d1c0-40b7-4a46-8c10-f926deeb0807

import Mathlib
import Definitions.hex_11.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMDblR
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_02.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryIdeleCharTrivialCongruentOneModuloStatement
import Definitions.hex_6a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartEqOneMulInvMemSplitCongruenceIdelesStatement
import Definitions.hex_f8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOneStatement
import Definitions.hex_20.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharEqOneOfTrivialSplitPlacesCM
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b2.hex_19.Thm_GlobalTheory_T_exists_finPart_eq_one_mul_inv_mem_split_congruence_ideles
import Theorems.hex_02.hex_7c.Thm_GlobalTheory_T_mem_closure_split_congruence_ideles_of_finPart_eq_one
import Theorems.hex_8c.hex_cd.Thm_GlobalTheory_T_unitaryIdeleChar_trivial_congruentOneModulo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
noncomputable section
open GlobalTheory GlobalTheory.HeckeSplitGen
namespace GlobalTheory.HeckeSplitGen
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ ν : (AF F ⊗[F] E)ˣ →* Circle, IsHeckeCharF ν →
      (∀ e, IsSplitIdemF σ e → ∀ x : (AF F ⊗[F] E)ˣ, (e + cAF σ e) * ((x : AF F ⊗[F] E) - 1) = (x : AF F ⊗[F] E) - 1 → ν x = 1) →
      ∀ x, ν x = 1 := by
  intro F E _ _ _ _ _ σ hcm ν hν hs
  obtain ⟨N, hN, hA⟩ := GlobalTheory.T.unitaryIdeleChar_trivial_congruentOneModulo F E ν hν.1
  have hH : grpHF σ N ≤ ν.ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x ((⟨k, rfl⟩ | ⟨e, he, hx⟩) | hx)
    · exact hν.2 k
    · exact hs e he x hx
    · exact hA x hx
  have hcl : closure (grpHF σ N : Set (AF F ⊗[F] E)ˣ) ⊆ ν.ker := by
    refine closure_minimal hH ?_
    have : (ν.ker : Set (AF F ⊗[F] E)ˣ) = ν ⁻¹' {1} := rfl
    rw [this]
    exact isClosed_singleton.preimage hν.1
  intro x
  obtain ⟨z, hz, hxz⟩ := GlobalTheory.T.exists_finPart_eq_one_mul_inv_mem_split_congruence_ideles F E σ hcm N hN x
  have h1 : ν (x * z⁻¹) = 1 := hH hxz
  have h2 : ν z = 1 := hcl (GlobalTheory.T.mem_closure_split_congruence_ideles_of_finPart_eq_one F E σ hcm N hN z hz)
  have : x = x * z⁻¹ * z := by group
  rw [this, map_mul, h1, h2, one_mul]
end GlobalTheory.HeckeSplitGen
