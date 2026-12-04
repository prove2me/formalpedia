-- Prove2me | solution 1 for GlobalTheory.GeoLevel.LiftChar.det_finR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:12:01.523487+00:00
-- url     : https://prove2.me/submissions/1fcb2aa9-76b7-474f-9b03-a20b58ca08b0

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_f0.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameProductCharacterInverse
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIntegralUnitRootNormOneAdele
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoLevel GlobalTheory.GeoLevel.LiftChar
variable {D : D7}
namespace GlobalTheory.GeoLevel.LiftChar
theorem _root_.solution (V : HSp D) {r : ℕ} (hr : V.rank = r) (κ : GA D V) :
    (finR V hr κ).1.det =
      swapAE D (finPart D ((matHom V κ).1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)).det) := by
  have e3 : (finR V hr κ).1.det = (finE V κ).1.det :=
    Matrix.det_reindex_self (finCongr hr) (finE V κ).1
  have e4 : (finE V κ).1.det = swapAE D (finHom V κ).1.det := ((swapAE D).map_det _).symm
  have e5 : (finHom V κ).1.det = finPart D (matHom V κ).1.det := ((finPart D).map_det _).symm
  exact e3.trans (e4.trans (congrArg (swapAE D) e5))
end GlobalTheory.GeoLevel.LiftChar
