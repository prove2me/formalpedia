-- Prove2me | solution 1 for GlobalTheory.Ker.Grp.cutM_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:00:21.832614+00:00
-- url     : https://prove2.me/submissions/06e74bba-6f59-40ea-8343-1cb8de00e212

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_c5.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneSubSmulPeirceCut
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Theorems.hex_98.hex_e5.Thm_GlobalTheory_Ker_Grp_cutM_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Grp
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.Ker.Grp
theorem _root_.solution {A : Type} [CommRing A] (p : R →+* A) (e : R) (he : e * e = e) (M : Matrix n n R)
    (h : M.map p = 1) : (cutM e he M).map p = 1 := by
  ext i j
  have h2 := congrFun (congrFun h i) j
  rw [Matrix.map_apply] at h2
  rw [Matrix.map_apply, cutM_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    map_add, map_mul, map_mul, h2, map_sub, map_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · rw [map_one]; ring
  · rw [map_zero]; ring
end GlobalTheory.Ker.Grp
