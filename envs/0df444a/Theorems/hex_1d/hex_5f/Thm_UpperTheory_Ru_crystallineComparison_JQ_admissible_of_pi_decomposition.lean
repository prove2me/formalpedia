-- Prove2me | Theorems.hex_1d.hex_5f.Thm_UpperTheory_Ru_crystallineComparison_JQ_admissible_of_pi_decomposition
-- name    : UpperTheory.Ru.crystallineComparison.JQ.admissible_of_pi_decomposition
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T16:00:10.187381+00:00
-- url     : https://prove2.me/theorems/1d5fd2d1-ce24-55e9-9220-1cc1b1565a68
-- title:
--   JQ: admissible of pi decomposition
-- statement:
--   The JQ construction uses the admissible of pi decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L92-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/AdmissibleOfPiDecomposition.lean#L92-L141

import Definitions.hex_74.hex_bf.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NilToPhiAlt
import Definitions.hex_37.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_AdmissibleSequenceExact
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelOfMem
import Definitions.hex_65.hex_3f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_AdmissibleOfPiDecomposition
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e9.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_proj
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst TensorProduct Module Matrix
open UpperTheory.Gal.crystallineComparison UpperTheory.Ru.crystallineComparison GlobalTheory.CrysSubRep
open UpperTheory UpperTheory.Ru UpperTheory.Ru.crystallineComparison UpperTheory.Ru.crystallineComparison.JQ
variable {F G B : Type} [Field F] [Group G] [AddCommGroup B] [Module F B] (σ : G → End F B) {L : Type} [Field L] [Algebra F L]
  {X Y Z : Type} [AddCommGroup X] [Module L X] [Module F X] [IsScalarTower F L X]
  [AddCommGroup Y] [Module L Y] [Module F Y] [IsScalarTower F L Y]
  [AddCommGroup Z] [Module L Z] [Module F Z] [IsScalarTower F L Z]

theorem UpperTheory.Ru.crystallineComparison.JQ.admissible_of_pi_decomposition {e : ℕ} (hB : Bound σ L e) {W : Type} [AddCommGroup W] [Module L W] [Module F W] [IsScalarTower F L W]
    [Module.Finite L W] (ρ : Representation L G W) {I : Type} [Fintype I] [DecidableEq I] (C : I → Type)
    [∀ i, AddCommGroup (C i)] [∀ i, Module L (C i)] [∀ i, Module F (C i)] [∀ i, IsScalarTower F L (C i)]
    (ρC : ∀ i, Representation L G (C i)) (E : W ≃ₗ[L] ∀ i, C i)
    (hE : ∀ i, Inter ρ (ρC i) (LinearMap.proj i ∘ₗ E.toLinearMap)) (hA : ∀ i, admitted σ e (ρC i)) : admitted σ e ρ := by sorry
