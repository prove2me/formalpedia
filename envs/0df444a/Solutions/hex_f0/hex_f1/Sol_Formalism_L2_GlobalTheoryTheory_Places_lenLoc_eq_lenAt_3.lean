-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.Places.lenLoc_eq_lenAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:33:53.204386+00:00
-- url     : https://prove2.me/submissions/5ebcab90-8117-4218-8394-edd71ff6e930

import Definitions.hex_63.hex_01.Def_Formalism_LocalToGlobal_GlobalTheory_Places
import Definitions.hex_3e.hex_dd.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLo
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_13.hex_c6.Def_Formalism_LogFactorialBounds_LogFactorialProofs_PrimeSum
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Places
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.HN Formalism.LFunctionChainParameters
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]
theorem solution (v : HeightOneSpectrum (𝓞 K)) (M N : Submodule (𝓞 K) V) :
    DV.lenLoc v N M = slopeLatticeData.lenAt (toFinPl v) M N := by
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
  | (try unfold DV.lenLoc; try unfold slopeLatticeData.lenAt; try unfold toFinPl; first | rfl | ring | abel | norm_num | simp_all | grind)
