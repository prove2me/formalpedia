-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.expS_copies
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:40:53.319363+00:00
-- url     : https://prove2.me/submissions/36c55d90-20bd-4ebb-88aa-60c8fbca4fd5

import Definitions.hex_12.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_IntSProd
import Definitions.hex_4e.hex_57.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqPairOfLogUnitGerm
import Theorems.hex_66.hex_97.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_smul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_e6.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hL
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_d8.hex_2b.Thm_Formalism_L2_FormalSeriesBounds_VP_og
import Theorems.hex_9e.hex_44.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_exp
import Theorems.hex_45.hex_aa.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_smul
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_f0.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_hasSubst_of_ordGE
import Theorems.hex_28.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_ordGE_one_iff
import Theorems.hex_da.hex_33.Thm_Formalism_L2_FormalSeriesBounds_ordGE_subst
import Theorems.hex_1d.hex_34.Thm_Formalism_UnitaryBoundIntegral_ubint_mvExp_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (Y : FBChart C V O dd) (n : ℕ) :
    FB.expS C ((Y.k : C) • ∑ b : Fin n, ev (n := n) ![pt C dd b] (Y.B.hL C Y.h Y.w0)) =
      ∏ b : Fin n, ev (n := n) ![pt C dd b] (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0)) := by
  have ha : ∀ b : Fin n, ∀ s : Fin 1 × Fin dd, MvPowerSeries.constantCoeff (![pt C dd b] s.1 s.2) = 0 := by
    intro b s
    simp [pt]
  have hc : ∀ b : Fin n, MvPowerSeries.constantCoeff (ev (n := n) ![pt C dd b] (Y.B.hL C Y.h Y.w0)) = 0 := fun b =>
    (ordGE_one_iff _).1 (ordGE_subst (VP.og (a := fun s : Fin 1 × Fin dd => ![pt C dd b] s.1 s.2) (ha b))
      ((ordGE_one_iff _).2 (VP.cc_hL Y)))
  have hs : ∀ b : Fin n, ev (n := n) ![pt C dd b] ((Y.k : C) • Y.B.hL C Y.h Y.w0) =
      (Y.k : C) • ev (n := n) ![pt C dd b] (Y.B.hL C Y.h Y.w0) := fun b =>
    MvPowerSeries.subst_smul (hasSubst_of_ordGE (VP.og (a := fun s : Fin 1 × Fin dd => ![pt C dd b] s.1 s.2) (ha b))) _ _
  rw [VP.expS_eq _ (cc_smul _ (by rw [map_sum]; exact Finset.sum_eq_zero fun b _ => hc b)), Finset.smul_sum,
    Formalism.UnitaryBoundIntegral.ubint_mvExp_sum _ _ (fun b _ => cc_smul _ (hc b))]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [VP.expS_eq _ (cc_smul _ (VP.cc_hL Y))]
  show _ = MvPowerSeries.subst (fun s : Fin 1 × Fin dd => ![pt C dd b] s.1 s.2) (mvExp _)
  rw [VP.subst_exp (ha b) (cc_smul _ (VP.cc_hL Y))]
  exact congrArg mvExp (hs b).symm
end Formalism.L2.FormalSeriesBounds.VP
