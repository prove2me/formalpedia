-- Prove2me | solution 1 for GlobalTheory.RatTrace.phase_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:20:04.50909+00:00
-- url     : https://prove2.me/submissions/1c109ea1-fe44-4f02-9fb1-234b7d335a0b

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_a7.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuumStatement
import Definitions.hex_bd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldPoincareSeriesLatticeFourierStatement
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteRationalPointsCompletedLattice
import Definitions.hex_90.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalIsometryVacuumScalarGaussSumIntegral
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_FinWeilO_symplOH_smul
import Theorems.hex_c9.hex_b0.Thm_GlobalTheory_FinWeilO_symplO_self
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_SplitScalar_symplOH_skew
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatTrace
open GlobalTheory.SplitScalar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.RatTrace
theorem _root_.solution {W : AE D} (hW : W + cA D W = 1) (U Y : WO S T)
    (hi : symplOH S T (W • (U + Y)) (U + Y) = symplOH S T (W • Y) Y) :
    symplOH S T (W • U) U + symplOH S T (U + Y) Y = symplO S T (cA D W • U) Y := by
  have h1 : symplOH S T Y Y = 0 := by rw [symplOH, symplO_self, mul_zero]
  have h2 : symplOH S T U Y = symplOH S T (W • U) Y + symplOH S T (cA D W • U) Y := by
    rw [← symplOH_add_left, ← add_smul, hW, one_smul]
  have h3 : symplOH S T (W • Y) U = -symplOH S T (cA D W • U) Y := by
    rw [symplOH_smul, symplOH_skew]
  rw [smul_add, symplOH_add_left, symplOH_add_right, symplOH_add_right] at hi
  rw [symplOH_add_left, ← symplOH_add_self]
  linear_combination hi + h1 + h2 - h3
end GlobalTheory.RatTrace
