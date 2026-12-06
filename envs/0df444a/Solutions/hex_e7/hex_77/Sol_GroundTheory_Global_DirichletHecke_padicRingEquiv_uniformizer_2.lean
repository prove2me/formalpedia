-- Prove2me | solution 2 for GroundTheory.Global.DirichletHecke.padicRingEquiv_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:57.558547+00:00
-- url     : https://prove2.me/submissions/76c3b5d9-da0d-4945-86e7-b422df9a606f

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
attribute [local simp] GroundTheory.Global.RationalSymbol.coe_primeRat



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup Topology WithZero
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol
variable {v : HeightOneSpectrum (𝓞 ℚ)}
namespace GroundTheory.Global.DirichletHecke
theorem _root_.solution (v : HeightOneSpectrum (𝓞 ℚ)) :
    padicRingEquiv v (uniformizer v : v.adicCompletion ℚ) = (prime v : ℚ_[prime v]) := by
  rw [uniformizer, padicRingEquiv_finiteProj_diagonal, coe_primeRat]
  push_cast
  rfl
end GroundTheory.Global.DirichletHecke
