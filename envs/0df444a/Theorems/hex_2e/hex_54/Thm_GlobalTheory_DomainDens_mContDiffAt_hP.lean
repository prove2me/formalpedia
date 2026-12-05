-- Prove2me | Theorems.hex_2e.hex_54.Thm_GlobalTheory_DomainDens_mContDiffAt_hP
-- name    : GlobalTheory.DomainDens.mContDiffAt_hP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:14:42.688607+00:00
-- url     : https://prove2.me/theorems/2e543fd7-5918-5737-83d9-d9fd0c60747c
-- title:
--   Domain Dens: m Cont Diff At h P
-- statement:
--   The Domain Dens construction uses the m Cont Diff At h P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CurvatureFormMatrixBoundedDomainModelMetricAtZer.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CurvatureFormMatrixBoundedDomainModelMetricAtZer.lean#L48-L51

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCompEquiv
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockSymApply
import Definitions.hex_f2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CurvatureFormMatrixBoundedDomainModelMetricAtZer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial Filter Topology ComplexConjugate
open GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.DomainDens
variable {ι : Type} [Fintype ι] {p q n : ℕ} (h : Fintype.card (ι × Fin p × Fin q) = n) (τ : ι)

theorem GlobalTheory.DomainDens.mContDiffAt_hP {k : WithTop ℕ∞} (x : ReciprocityTheory.L2DbarEstimates.V n) :
    MContDiffAt k (fun u => Formalism.DegreeFormula.hP (flatCoordinateMatrixBlock h τ u)) x := by sorry
