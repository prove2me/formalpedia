-- Prove2me | solution 1 for GlobalTheory.SlopeRec.LiftData.exists_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:02:19.718524+00:00
-- url     : https://prove2.me/submissions/90a1bd35-9610-4d61-acfa-b75aef4f5065

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_13.hex_7c.Thm_GlobalTheory_SlopeRec_exists_isDeepLevel
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_26.hex_50.Thm_GlobalTheory_LevDesc_IsTypeLevel_nonempty_typeFrame
import Theorems.hex_ba.hex_d9.Thm_GlobalTheory_SlopeRec_exists_chars
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_SlopeRec_sig_eq
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
namespace LiftData
theorem _root_.solution (L : SizeData₂ D) (hT : LawsJ T) (i : Fin D.R.m) (h5 : 5 ≤ D.host.splitBound)
    (h15 : Nat.Coprime 15 (D.host.g 0 * D.host.g 1)) :
    ∃ Y : LiftData T i, IsDeepLevel L T ((i : ℕ) + 1) Y.Xo Y.c Y.U Y.dict ∧ IsGenericFamily Y.ψ ∧
      IsGeneratorFamily Y.om := by
  obtain ⟨l, Xo, c, U, dict, h1, ht, ζ, hζ⟩ := exists_isDeepLevel L hT (inR_succ i) h5 h15
    (n := ∏ k, D.host.g k * (D.host.g k - 1)) (Finset.prod_pos fun k _ => Nat.mul_pos (D.host.g_prime k).pos
      (Nat.sub_pos_of_lt (D.host.g_prime k).one_lt)).ne'
  obtain ⟨⟨ψ, hψ⟩, om, hom⟩ := exists_chars hζ
  obtain ⟨fr⟩ := ht.nonempty_typeFrame (sig_eq hT.pins (inR_succ i)).2.2
  exact ⟨⟨l, ht, Xo, c, U, dict, fr, ψ, om, 0⟩, h1, hψ, hom⟩
end LiftData
end GlobalTheory.SlopeRec
