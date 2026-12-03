-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.isUnitaryRep_Rcusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:16:50.257496+00:00
-- url     : https://prove2.me/submissions/a5cb20c6-dde6-4f2c-8ec1-ff634bc05eb0

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompactLatticeGL
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_f0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteTopologyRatN
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Theorems.hex_ec.hex_17.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_isUnitaryRep
import Theorems.hex_c9.hex_da.Thm_GlobalTheory_AutomorphicL2Unitary_isUnitaryRep_R


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.OpTrace GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable (μ : Measure (GA E a))
variable {μ} {φ : GA E a → ℂ} {V : Submodule ℂ (Sm E a)} {F : L2 (latticeGL E a) μ}
variable [μ.IsHaarMeasure]
variable [μ.IsMulRightInvariant]
variable (μ)
namespace GlobalTheory.CuspRep.CuspidalL2GL
theorem _root_.solution : IsUnitaryRep (Rcusp μ) :=
  (isSubrep_L2cusp μ).isUnitaryRep (isUnitaryRep_R (latticeGL E a) μ)
end GlobalTheory.CuspRep.CuspidalL2GL
