-- Prove2me | solution 2 for GlobalTheory.GeoLevel.finR_rfl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:47:22.064226+00:00
-- url     : https://prove2.me/submissions/d94981af-674a-475a-88f1-056ccc3b0040

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_1a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupLiftsToParahoricLevelStatement
import Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
theorem solution {D : D7} (V : HSp D) (κ : GA D V) : finR V rfl κ = finE V κ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
