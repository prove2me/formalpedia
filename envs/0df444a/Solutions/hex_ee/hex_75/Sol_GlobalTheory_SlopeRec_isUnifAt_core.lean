-- Prove2me | solution 1 for GlobalTheory.SlopeRec.isUnifAt_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T12:18:56.495399+00:00
-- url     : https://prove2.me/submissions/7c1b225b-5e60-4c98-b619-5acbf271fbcd

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7d.hex_87.Thm_GlobalTheory_LettersCheck_isInfEmb_unique
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_5a.hex_59.Thm_ReciprocityTheory_PGsh_b4
import Theorems.hex_3b.hex_8b.Thm_UpperTheory_Reformulated_B_Qh26_isInfEmb_unique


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
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
variable {T : CoreJ D} (h : T.Q.Pins) {i : Fin D.R.m} (Y : LiftData T i) [StarRing Y.c.F] (CI C2 : ℝ)
namespace GlobalTheory.SlopeRec
theorem _root_.solution (hT : LawsJ T) {j : ℕ} (hj : InR D j) {σ : T.Q.c.F →+* ℂ} (hσ : GoodEmb T.Q.c σ) {V : HSp D}
    (hV : T.V j σ = V) : GlobalTheory.IndefiniteRowSideFullHecke.HalfLatticeTypes.IsUnifAt (T.U j σ) V
      (fun g => T.dict j σ (cast (congrArg (GA D) hV.symm) g)) (T.iota j) := by
  subst hV
  obtain ⟨hr, g, e, F, ik, φ, th, b1, b2, b3, b4⟩ := hT.adPin j hj σ hσ
  obtain ⟨th', hr', c1, c2⟩ := hT.dictU j hj σ hσ
  obtain ⟨_, hm⟩ := hT.modelW j hj σ hσ
  obtain rfl : th' = th := funext fun k => funext fun τ => GlobalTheory.LettersCheck.isInfEmb_unique _ _ _ (c1 k τ) (b3 k τ)
  refine ⟨hT.unf j hj σ hσ, hr, T.Kf j σ, th', T.x₀ j σ, g, e, F, ik, φ, hm, hT.familyUniformisationBasePointOrthogonal j hj σ hσ, ?_, b3, c2, b1, b2, b4⟩
  rw [hT.pins.2.1.1]
  exact hT.levelK j hj σ hσ
end GlobalTheory.SlopeRec
