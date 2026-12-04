-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdmIwa.RamifiedPrimeLengthBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:16:52.914083+00:00
-- url     : https://prove2.me/submissions/399ba25e-e90d-439f-a458-1e103bf0b4de

import Mathlib
import Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviModulusOneLinearReductiveExpMulExpStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraAnalyticityStatement
import Definitions.hex_9f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudoCoefficientUnitaryPqStatement
import Definitions.hex_a1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HarishChandraCharactersOfInputsStatement
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_92.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleOfLinearReductive
import Theorems.hex_b8.hex_2b.Thm_GlobalTheory_CompanionTheory_AdmIwa_admissible_of_polynomial_identity
import Theorems.hex_4b.hex_9d.Thm_CompanionTheory_D_gk_admitted_exists_averaging_operator
import Theorems.hex_26.hex_e0.Thm_CompanionTheory_D_gk_admitted_finite_rank_of_irreducible_unitary
import Theorems.hex_d3.hex_78.Thm_CompanionTheory_D_gk_admitted_goodPI_of
import Theorems.hex_d4.hex_82.Thm_CompanionTheory_D_gk_admitted_small_irreducible_representation
import Theorems.hex_8b.hex_23.Thm_CompanionTheory_D_gk_admitted_transfer_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdmIwa
open CompanionTheory.D.gk.admitted
variable {n : ℕ}
variable {G : Set (Matrix (Fin n) (Fin n) ℂ)}
variable [hG : Fact (GlobalTheory.LinRed.IsLinRed G)]
namespace GlobalTheory.CompanionTheory.AdmIwa
theorem _root_.solution {n : ℕ} {G : Set (Matrix (Fin n) (Fin n) ℂ)} (hLR : GlobalTheory.LinRed.IsLinRed G)
    (h : PositivityTheory.Tls2.Iua.IwaOn G) : PositivityTheory.Tls2.Iua.AdmG G :=
  admissible_of_polynomial_identity finite_rank_of_irreducible_unitary (goodPI_of small_irreducible_representation) transfer_holds exists_averaging_operator hLR h
end GlobalTheory.CompanionTheory.AdmIwa
