-- Prove2me | solution 1 for GlobalTheory.UnitConst.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:38:38.243702+00:00
-- url     : https://prove2.me/submissions/043b995d-ed15-4cec-b31d-9bf936ecb03f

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
import Theorems.hex_8d.hex_e3.Thm_GlobalTheory_GeoLevel_exists_const_rdU_of_moveMatch
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_LevelCusp_IsMatch_dmin_eq
import Theorems.hex_42.hex_fe.Thm_GlobalTheory_LevelCusp_cabs_gen_eq_one_of_move
import Theorems.hex_dd.hex_0b.Thm_GlobalTheory_UnitConst_comp_eq_of_moveMatch
import Theorems.hex_f6.hex_4d.Thm_GlobalTheory_UnitConst_rdU_eq_of_moveMatch
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
theorem solution (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hU : Formalism.L2.PjFree.IsUnf U) (hE : ∀ k, ExactAt U k)
    (hs : ρ ≫ Xo.s = Xo.s) {k₀ k₀' : U.Comp} {δ₀ : GL (Fin r) E} {h₀ : IsMatch (U.X k₀) (U.X k₀') δ₀}
    (m₀ : MoveMatch U U k₀ k₀' h₀ ρ ν) (n : ℕ) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ w, Dom w n → ∀ f ∈ sec Xo c w n, ∀ f' ∈ sec Xo c w n,
      (∀ y y' : FrPt Xo c (CAt σ), FrMove ρ ν y y' → evR Xo c f' y = evR Xo c f y') →
      ∀ (k k' : U.Comp) (δ : GL (Fin r) E) (h : IsMatch (U.X k) (U.X k') δ), k = k₀ → MoveMatch U U k k' h ρ ν →
      ∀ x ∈ (U.X k).dom, Formalism.L2.PjFree.rdU U f' k x = ε * Formalism.L2.PjFree.rdU U f k' (lact δ (castFr h.psi x)) := by
  obtain ⟨ε, hε, he⟩ := exists_const_rdU_of_moveMatch E H Dw l Xo c σ r U U hσ hU hU k₀ k₀' δ₀ h₀ ρ ν hs m₀
    (fun x y' t hx hm hb => cabs_gen_eq_one_of_move E H Dw l Xo c σ r U hσ hU ρ ν k₀ k₀' x _ y' t hm hb hx
      (fun τ i => (congrArg norm (h₀.dmin_eq x.1 τ i)).trans (hx _ i))) n
  refine ⟨ε, hε, fun w hD f hf f' hf' hv k k' δ h hk m x hx => ?_⟩
  subst hk
  obtain rfl := comp_eq_of_moveMatch hU hs m₀ m
  rw [he w hD f hf f' hf' hv x hx, rdU_eq_of_moveMatch hs (hE _) m₀ m hD hf hx]
