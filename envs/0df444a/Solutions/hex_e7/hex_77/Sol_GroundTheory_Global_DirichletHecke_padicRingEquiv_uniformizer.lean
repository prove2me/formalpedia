-- Prove2me | solution 1 for GroundTheory.Global.DirichletHecke.padicRingEquiv_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:25:58.744884+00:00
-- url     : https://prove2.me/submissions/88247c9c-5ce4-4fc9-9c89-06a63af8dd21

import Mathlib
import Definitions.hex_c4.hex_79.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHecke
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Theorems.hex_07.hex_3a.Thm_GroundTheory_Global_RationalSymbol_coe_primeRat
import Theorems.hex_fb.hex_58.Thm_GroundTheory_Global_RationalSymbol_padicRingEquiv_finiteProj_diagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}
theorem solution (v : HeightOneSpectrum (𝓞 ℚ)) :
    padicRingEquiv v (uniformizer v : v.adicCompletion ℚ) = (prime v : ℚ_[prime v]) := by
  rw [uniformizer, padicRingEquiv_finiteProj_diagonal, coe_primeRat]
  push_cast
  rfl
