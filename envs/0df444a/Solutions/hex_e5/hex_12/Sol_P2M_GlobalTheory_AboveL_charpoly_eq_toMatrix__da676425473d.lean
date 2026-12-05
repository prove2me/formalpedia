-- Prove2me | solution 1 for P2M_GlobalTheory_AboveL_charpoly_eq_toMatrix__da676425473d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:05:05.846602+00:00
-- url     : https://prove2.me/submissions/736cb450-0344-44e4-a96d-3ec498998e6a

import Mathlib
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RestrictsSelf
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEq
import Definitions.hex_50.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharPolEqOfDegNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AboveL
open GlobalTheory GlobalTheory.AboveL
theorem solution {n : ℕ} (f : Module.End ℂ (Fin n → ℂ)) :
    f.charpoly = (LinearMap.toMatrix' f).charpoly := by
  rw [← LinearMap.charpoly_toMatrix f (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix']
