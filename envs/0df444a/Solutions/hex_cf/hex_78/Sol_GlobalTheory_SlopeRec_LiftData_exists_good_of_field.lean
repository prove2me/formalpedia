-- Prove2me | solution 1 for GlobalTheory.SlopeRec.LiftData.exists_good_of_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T14:19:09.806425+00:00
-- url     : https://prove2.me/submissions/39d3be3c-3852-48b0-9492-c68cb1bb1e7b

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_05.hex_06.Thm_GlobalTheory_SlopeRec_exists_isDeep_of_field
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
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
theorem _root_.solution (hT : LawsJ T) (i : Fin D.R.m) (hi : (i : ℕ) + 1 = D.R.m) {l : Level T.Q.H}
    (hl : l.M = levDeep D L ∧ l.A = 1 ∧ T.Q.l.Dvd l) (ht : IsTypeLevel l) (Xo : Moduli (T.Q.Dw ((i : ℕ) + 1)) l)
    (c : Coeff l) (le : T.Q.c.F ≤ c.F)
    (hG : letI := (GlobalTheory.IndefiniteRowSideFullHecke.HalfLatticeTypes.incl (T := T) le).toAlgebra; IsGalois T.Q.c.F c.F)
    (hF : FnAlgClosed Xo c) (hK : KPsiIn (Dw := T.Q.Dw ((i : ℕ) + 1)) c)
    (hs : Real.log (Module.finrank ℚ c.F) ≤ (numAt Q ((i : ℕ) + 1)).dP ∧
      Real.log (rootDiscr c.F) ≤ (numAt Q ((i : ℕ) + 1)).rP)
    (hr : HasLevelRoots D.host T.Q.c.F) {ζ : c.F} (hζ : IsPrimitiveRoot ζ (∏ k, D.host.g k * (D.host.g k - 1))) :
    ∃ Y : LiftData T i, Y.Good Q := by
  obtain ⟨U, dict, h1⟩ := exists_isDeep_of_field (Xo := Xo) hT (inR_succ i) hl le hG hF hK hs
  obtain ⟨⟨ψ, hψ⟩, om, hom⟩ := exists_chars hζ
  obtain ⟨fr⟩ := ht.nonempty_typeFrame (sig_eq hT.pins (inR_succ i)).2.2
  exact ⟨⟨l, ht, Xo, c, U, dict, fr, ψ, om, 0⟩, h1, hr, hψ, hom, fun h => absurd hi h.ne⟩
end LiftData
end GlobalTheory.SlopeRec
