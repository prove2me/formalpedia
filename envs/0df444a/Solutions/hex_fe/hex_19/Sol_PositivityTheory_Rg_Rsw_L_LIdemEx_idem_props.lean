-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LIdemEx.idem_props
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:24:28.465205+00:00
-- url     : https://prove2.me/submissions/535ec0de-1da3-4b90-8838-4a4bb801350e

import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Theorems.hex_81.hex_04.Thm_PositivityTheory_Rg_Rsw_L_LIdemEx_ae_ext
import Theorems.hex_da.hex_26.Thm_PositivityTheory_Rg_Rsw_L_LIdemEx_compInf_cA
import Theorems.hex_b7.hex_e1.Thm_PositivityTheory_Rg_Rsw_L_LIdemEx_cv_cA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LIdemEx
variable {D : D7}
theorem solution (S : Finset (Pl D)) (e : AE D) (he : IsIdem S e) : e * e = e ∧ cA D e = e := by
  classical
  refine ⟨ae_ext _ _ (fun w => ?_) (fun v => ?_), ae_ext _ _ (fun w => ?_) (fun v => ?_)⟩
  · rw [map_mul, he.1 w, one_mul]
  · rw [map_mul, he.2 v]
    split_ifs <;> simp
  · rw [compInf_cA, he.1 w, RingHom.map_one]
  · rw [cv_cA, he.2 v]
    split_ifs <;> simp
