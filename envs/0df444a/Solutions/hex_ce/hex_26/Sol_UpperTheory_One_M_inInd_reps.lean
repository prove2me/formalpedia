-- Prove2me | solution 1 for UpperTheory.One.M.inInd_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:03:35.226105+00:00
-- url     : https://prove2.me/submissions/5217661b-f075-498b-b638-4fe14fe7ee1b

import Definitions.hex_c4.hex_b1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_IsIrreducibleOfIsIrrRep
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSupportCompatible
import Definitions.hex_04.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_SupportCompat
import Theorems.hex_d9.hex_95.Thm_UpperTheory_One_M_mapsToProd_tw
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2c.hex_df.Thm_GlobalTheory_SerSys_SuppTame_isIrrRep_of_isIrreducible
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_80.hex_57.Thm_Ysupp_IrreducibleSupport_isIrrRep_of_isIrreducible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
open UpperTheory UpperTheory.One UpperTheory.One.M
open GlobalTheory GlobalTheory.SerSys GlobalTheory.LocGL GlobalTheory.SmGL GlobalTheory.SplitWeil
namespace UpperTheory.One.M
theorem _root_.solution {g : ℕ} [Fact g.Prime] {π : Supp.GLRep g} {L : List (Supp.GLRep g)} (h : Supp.InInd π L) :
    ∀ y : List (IrrGL ℚ_[g]), List.Forall₂ (fun (ρ : Supp.GLRep g) (x : IrrGL ℚ_[g]) =>
      ∃ (hs : GlobalTheory.PRep.IsSmooth ρ.2.ρ) (hi : ρ.2.ρ.IsIrreducible), (IrrGL.of ρ.2.ρ hs hi).Inert x) L y →
      Supp.InInd π (y.map fun x => ⟨x.1, Rep.of x.rep⟩) := by
  induction h with
  | nil π h0 hi =>
    intro y hy
    cases hy
    exact .nil π h0 hi
  | cons π σ ρ S hπ hρ _ hM ih =>
    intro y hy
    cases hy with
    | cons h1 h2 =>
      obtain ⟨hs, hi, μ, hμ, rfl⟩ := h1
      let φ := (GlobalTheory.TypeRec.TwistInert.twistEquiv (IrrGL.equivOf ρ.2.ρ hs hi) (detChar (Fin ρ.1) μ)).trans
        (IrrGL.twEquiv (IrrGL.of ρ.2.ρ hs hi) μ (isSmoothChar_of_isUnram hμ))
      refine .cons π σ _ _ hπ (Ysupp.IrreducibleSupport.isIrrRep_of_isIrreducible (IrrRep.irr _)) (ih _ h2)
        (mapsToProd_tw μ (fun u => hμ _ ?_) φ.toLinearEquiv (fun y v => ?_) hM)
      · have hn : ‖((u : ℤ_[g]) : ℚ_[g])‖ = 1 := PadicInt.norm_units u
        have a1 := GlobalTheory.SplitWeil.padic_valuation_lt_iff g ((u : ℤ_[g]) : ℚ_[g]) 1
        have a2 := GlobalTheory.SplitWeil.padic_valuation_lt_iff g 1 ((u : ℤ_[g]) : ℚ_[g])
        rw [hn, map_one, norm_one] at a1 a2
        exact le_antisymm (not_lt.1 fun h => lt_irrefl _ (a2.1 h)) (not_lt.1 fun h => lt_irrefl _ (a1.1 h))
      · rw [← map_smul]
        exact (LinearMap.congr_fun (φ.isIntertwining' y) v).symm
end UpperTheory.One.M
