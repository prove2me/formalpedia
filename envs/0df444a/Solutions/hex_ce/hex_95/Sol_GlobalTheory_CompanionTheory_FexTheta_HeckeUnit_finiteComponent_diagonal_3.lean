-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.FexTheta.HeckeUnit.finiteComponent_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:36:26.917086+00:00
-- url     : https://prove2.me/submissions/c56c1bb7-a3d7-47ab-8d7c-7e1cd3fde778

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d3.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductFormulaGlobalCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.HeckeUnit
open GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
theorem solution (w : PlK K) (κ : Kˣ) :
    IdeleGroup.finiteComponent w (IdeleGroup.toFinite K (IdeleGroup.diagonal K κ)) = atW w κ := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold IdeleGroup.finiteComponent; try unfold IdeleGroup.toFinite; try unfold IdeleGroup.diagonal; first | rfl | ring | abel | norm_num | simp_all | grind)
