-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.model_aHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:40:31.237374+00:00
-- url     : https://prove2.me/submissions/f4661e5e-47c0-4604-aa02-15d12e8ac4bc

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_f8.hex_77.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_model_star_c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) (hS : IsStarLevel L) {l0 : ℕ}
    (hst : IsLevelStart L (MA.startM P (MA.DQ P) l0))
    (hSi : SitesOK (K := ℂ) (MA.startM P (MA.DQ P) l0).QQ (MA.sites P (MA.DQ P))) :
    TL.AHyp L (MA.startM P (MA.DQ P) l0) := by
  refine ⟨hS, hst, fun l => (model_star_c hM l).1, fun l => (model_star_c hM l).2.1,
    fun l => (model_star_c hM l).2.2, fun Y i j x hx => ?_⟩
  have h : ∀ l, ∀ x ∈ ops (⟨L.p l, L.c l, L.ci l⟩ : Site (MA.A P (MA.DQ P))),
      Commute ((MA.startM P (MA.DQ P) l0).QQ Y i j) x := fun l => by
    have := (hSi.1 (MA.siteA P (MA.DQ P) l) (by simp [MA.sites, List.mem_ofFn])).2 Y i j
    rw [hM.1, hM.2.2.1, hM.2.2.2.1]
    exact this
  rcases hx with (((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩)
  · exact h l _ (Or.inl (Or.inl rfl))
  · have := h l (-L.pb l) (Or.inr (Or.inl (by rw [← (model_star_c hM l).1, star_star])))
    simpa using this.neg_right
  · exact h l _ (Or.inl (Or.inr (Or.inl rfl)))
  · exact h l _ (Or.inl (Or.inr (Or.inr rfl)))
  · exact h l _ (Or.inr (Or.inr (Or.inl (by rw [← (model_star_c hM l).2.1, star_star]))))
  · exact h l _ (Or.inr (Or.inr (Or.inr (by rw [← (model_star_c hM l).2.2, star_star]; rfl))))
end Formalism.FourierDecayAlt.P.NormalFormRelations
