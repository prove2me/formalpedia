-- Prove2me | Theorems.hex_04.hex_fc.Thm_GlobalTheory_UnitConst_lact_one_cast
-- name    : GlobalTheory.UnitConst.lact_one_cast
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:59:57.82646+00:00
-- url     : https://prove2.me/theorems/04fc41f2-1ecb-5a40-af34-8ceab00fb3fb
-- title:
--   Unit Const: lact one cast
-- statement:
--   The Unit Const construction uses the lact one cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulVecMemIdealLatHat.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MulVecMemIdealLatHat.lean#L60-L63

import Mathlib
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LevelGroupLifts
import Definitions.hex_8e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GeneralDiagonalMatrix
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_63.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyUnfoldingCompat
import Definitions.hex_29.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchingDeterminantRootOfUnity
import Definitions.hex_ef.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTraceFormLattice
import Definitions.hex_b4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstMulReadingOfMovedSectionAtFrame
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformFamilyComponentIndex
import Definitions.hex_35.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MovedSectionReadingEqMovedFrameReadingStatement
import Definitions.hex_61.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpace
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AbsGeneratorRatioEqOneOfUnitFrameMove
import Definitions.hex_3c.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ActLevFullLevelGroupFramedPoints
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Definitions.hex_e1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvariance
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_01.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecMemIdealLatHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitConst
open NumberField AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.GeoLevel GlobalTheory.LevelCusp
open GlobalTheory.Dict (castFr)
open GlobalTheory.FrameNorm (IsUnitFr)
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
omit [NumberField E] [IsCMField E]

theorem GlobalTheory.UnitConst.lact_one_cast {Ψ : Finset (E →+* ℂ)} (h : Ψ = Ψ) (x : Frame Ψ r) : lact 1 (castFr h x) = x := by sorry
