-- Prove2me | solution 1 for GlobalTheory.LevelHecke.Main.torsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:40:16.522437+00:00
-- url     : https://prove2.me/submissions/fe57473e-9cbc-4759-a642-b8e478d89d66

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_b3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumPairsAboveEqAffineHyperplaneStatement
import Definitions.hex_04.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfUpSumOfNormStatement
import Definitions.hex_a3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelPrimeUnramifiedUniformizerStatement
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivariantLocalPairMapAdelicStatement
import Definitions.hex_84.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardLevelMoveIncidenceOfPairsStatement
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DownwardLevelMoveReachesKernelLatticeStatement
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicFormValuesNearPointSpecStatement
import Definitions.hex_e2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorMemAdelicFormsStatement
import Definitions.hex_e8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardHeckeOperatorCommuteDiamondStatement
import Definitions.hex_e5.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpwardOperatorPreservesRationalityStatement
import Definitions.hex_63.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedFormsCommensurableOfUStableInjectiveStatement
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeUOperatorRationalInvertibleRamifiedForms
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.Main
variable {D : D7} {u : D.what₂.Word} (T : Forms0 D u)
namespace GlobalTheory.LevelHecke.Main
theorem _root_.solution (x : Fin (D.R.N 0) → D.host.E) (h : (((D.mem u).A.T : ℕ) : 𝓞 D.host.E) • x = 0) : x = 0 := by
  rw [Nat.cast_smul_eq_nsmul] at h
  exact (smul_eq_zero.1 h).resolve_left (D.mem u).A.T_prime.ne_zero
end GlobalTheory.LevelHecke.Main
