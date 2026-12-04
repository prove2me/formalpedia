-- Prove2me | solution 1 for GlobalTheory.LineDegMono.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:21:03.857011+00:00
-- url     : https://prove2.me/submissions/815885b8-ac2e-4344-920a-c593e7d3c86b

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f
import Definitions.hex_dc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogHeightBoundFromInequalityStatement
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_db.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetSlopeDegreeInequalityStatement
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_59.hex_09.Def_ReciprocityTheory_GeometryOfNumbers_MatrixArithmetic_WeakMatSt
import Definitions.hex_24.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerTer
import Definitions.hex_93.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDegreeLeUnderEmbedding
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_e7.hex_37.Thm_GlobalTheory_LocalUnitApproximation_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LineDegMono
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.LineDegMono
theorem _root_.solution (M : Submodule (𝓞 K) (Fin n → K)) {y : Fin n → K}
    (hy : y ∈ Submodule.span K (M : Set (Fin n → K))) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ d • y ∈ M := by
  first
  | exact @_root_.GlobalTheory.LocalUnitApproximation.main
  | exact _root_.GlobalTheory.LocalUnitApproximation.main
  | (apply _root_.GlobalTheory.LocalUnitApproximation.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.LocalUnitApproximation.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.LocalUnitApproximation.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.LocalUnitApproximation.main ..)
end GlobalTheory.LineDegMono
