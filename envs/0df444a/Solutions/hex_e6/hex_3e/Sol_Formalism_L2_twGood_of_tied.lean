-- Prove2me | solution 1 for Formalism.L2.twGood_of_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:21:52.687977+00:00
-- url     : https://prove2.me/submissions/483b8ee7-e952-4cdb-a1b6-7888a562c1bc

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_09.hex_9e.Thm_Formalism_L2_twGoodAt_of_tied
import Theorems.hex_df.hex_81.Thm_Formalism_L2_twConjAt_of_tied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
namespace Formalism.L2
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (N0 : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, (Fm.D x i).ntw.Tw → ℕ)
    (x0 : ℝ) (h : ∀ x ≥ x0, ∀ (hx : Fm.x1 < x) (i : Fm.Ix x),
      NChoiceTied (Fm.D x i) (Fm.ex x hx i).nch (twInRec (Fm.D x i) (Fm.ex x hx i).xd (N0 x hx i)) (avDesign (Fm.D x i)) ∧
      Formalism.MainNotions.IntegralHeckeEveryConjugate (Fm.D x i) (BlochKatoReduction.bk0 (Fm.D x i)) (twE Fm x hx i) (N0 x hx i) ∧
      ∀ w, TwistedAt (Fm.D x i) w →
        (Fm.D x i).ntw.NonzeroIndexPlace ((Fm.ex x hx i).nch.twI w) ∧
        BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 (Fm.D x i)) ((Fm.ex x hx i).nch.twI w) ∧
          (twInRec (Fm.D x i) (Fm.ex x hx i).xd (N0 x hx i)).Ok ((Fm.ex x hx i).nch.twI w)) :
    TwGood Fm := by
  unfold TwGood TwGoodE
  refine ⟨x0, fun x hx0 hx i => ?_⟩
  obtain ⟨hT, hconds, hw⟩ := h x hx0 hx i
  exact ⟨twConjAt_of_tied hT, N0 x hx i, (twInRec (Fm.D x i) (Fm.ex x hx i).xd (N0 x hx i)).S,
    twGoodAt_of_tied hT hconds (fun w hw' => (hw w hw').1) (fun w hw' => (hw w hw').2.1)
      (fun w hw' => (hw w hw').2.2)⟩
end Formalism.L2
