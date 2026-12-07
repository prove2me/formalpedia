-- Prove2me | solution 1 for GlobalTheory.UnitConst.comp_eq_of_moveMatch
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:12:00.385105+00:00
-- url     : https://prove2.me/submissions/7943982d-b04d-4cc2-98a8-0997bdfee1b5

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
import Theorems.hex_0b.hex_43.Thm_GlobalTheory_GeoLevel_exists_frBor_gen
import Theorems.hex_33.hex_6a.Thm_GlobalTheory_exists_unique_frMove
import Theorems.hex_66.hex_b8.Thm_GlobalTheory_frames_isConnected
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
variable {U : Formalism.L2.PjFree.Unf Xo c σ r} {ρ : Xo.X ⟶ Xo.X} {ν : SABMap Xo.univ.t Xo.univ.t ρ}
theorem solution (hU : Formalism.L2.PjFree.IsUnf U) (hs : ρ ≫ Xo.s = Xo.s) {k k' k'' : U.Comp}
    {δ δ' : GL (Fin r) E} {h : IsMatch (U.X k) (U.X k') δ} {h' : IsMatch (U.X k) (U.X k'') δ'}
    (m : MoveMatch U U k k' h ρ ν) (m' : MoveMatch U U k k'' h' ρ ν) : k' = k'' := by
  obtain ⟨x, hx⟩ := (GlobalTheory.frames_isConnected E r (U.X k)).nonempty
  obtain ⟨y, hy⟩ := (GlobalTheory.exists_unique_frMove E H Dw l Xo c ρ ν hs _ (U.un k ⟨x, hx⟩)).1
  obtain ⟨a1, a2⟩ := m _ y hy
  obtain ⟨b1, b2⟩ := m' _ y hy
  obtain ⟨t, ht⟩ := exists_frBor_gen _ _ (b1.symm.trans a1) (b2.symm.trans a2)
  obtain ⟨_, -, _, -, e⟩ := (hU.2.2.2.1 _ _ _ _).1 ⟨_, ht⟩
  exact (congrArg Sigma.fst e).symm
