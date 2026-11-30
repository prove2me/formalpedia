-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeNilp.exists_matrix_mul_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:07:48.601255+00:00
-- url     : https://prove2.me/submissions/ac1358c0-cb17-4875-ae40-8e6a34588d81

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_90.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorsCommuteOnFixed
import Definitions.hex_f4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantOrbit
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
import Definitions.hex_a1.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenLeft
import Theorems.hex_68.hex_03.Thm_GlobalTheory_CompanionTheory_HeckeNilp_exists_mul_pow_mem
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeNilp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.HeckeNilp
theorem _root_.solution {N : ℕ} (A : Matrix (Fin N) (Fin N) k) :
    ∃ e : ℕ, ∀ e', e ≤ e' → ∀ i j, A i j * ((Zls.unif k : 𝒪[k]) : k) ^ e' ∈ 𝒪[k] := by
  choose f hf using fun p : Fin N × Fin N => exists_mul_pow_mem (A p.1 p.2)
  refine ⟨Finset.univ.sup f, fun e' he i j => ?_⟩
  have h1 : f (i, j) ≤ e' := (Finset.le_sup (Finset.mem_univ (i, j))).trans he
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [pow_add, ← mul_assoc]
  exact mul_mem (hf (i, j)) (pow_mem (Zls.unif k).2 t)
end GlobalTheory.CompanionTheory.HeckeNilp
