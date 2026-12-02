-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.valuation_eq_self_of_unit_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:38.231259+00:00
-- url     : https://prove2.me/submissions/4fe188ba-231f-4a64-997e-970962378230

import Definitions.hex_fe.hex_0e.Def_Formalism_LocalToGlobal_CharacterGerms_GermLiftSelfSt
import Definitions.hex_1a.hex_e2.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationEqSelfOfUnitGerm
import Theorems.hex_04.hex_23.Thm_P2M_Formalism_L2_FormalSeriesBounds_VP_cc_mvExp__a585da84af78
import Theorems.hex_03.hex_98.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_two_var_mul
import Theorems.hex_21.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_two_var_prod
import Theorems.hex_94.hex_99.Thm_Formalism_L2_FormalSeriesBounds_VP_pullback_two_var_one
import Theorems.hex_52.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_VP_pullS_exp
import Theorems.hex_d3.hex_e8.Thm_Formalism_BaseCaseIdentities_HasWtG_mul
import Theorems.hex_48.hex_3f.Thm_Formalism_BaseCaseIdentities_HasWt_mul
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_bb.hex_13.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mul
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_15.hex_6f.Thm_Formalism_L2_FormalSeriesBounds_EqOn_rename
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_ab.hex_eb.Thm_Formalism_L2_FormalSeriesBounds_VP_IntS_X
import Theorems.hex_2c.hex_ea.Thm_Formalism_L2_FormalSeriesBounds_VP_IntS_prod
import Theorems.hex_e6.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_hL
import Theorems.hex_11.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_ptPl
import Theorems.hex_66.hex_97.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_smul
import Theorems.hex_f6.hex_b3.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_copies
import Theorems.hex_3d.hex_c0.Thm_Formalism_L2_FormalSeriesBounds_VP_expS_eq
import Theorems.hex_32.hex_c7.Thm_Formalism_L2_FormalSeriesBounds_VP_hco_of_img
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs
import Theorems.hex_f3.hex_a4.Thm_Formalism_L2_FormalSeriesBounds_VP_intInv
import Theorems.hex_29.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_VP_jet_orb
import Theorems.hex_11.hex_a5.Thm_Formalism_L2_FormalSeriesBounds_VP_linPull_mul
import Theorems.hex_b3.hex_51.Thm_Formalism_L2_FormalSeriesBounds_VP_linPull_prod
import Theorems.hex_37.hex_85.Thm_Formalism_L2_FormalSeriesBounds_VP_logCoordG
import Theorems.hex_2a.hex_23.Thm_Formalism_L2_FormalSeriesBounds_VP_pullS_plane
import Theorems.hex_06.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_VP_rowCopy_mul_exp
import Theorems.hex_f9.hex_d2.Thm_Formalism_L2_FormalSeriesBounds_VP_rowOf_mul
import Theorems.hex_15.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_VP_rowOf_prod
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_FormalSeriesBounds_VP_rowOf_toAllS
import Theorems.hex_c3.hex_90.Thm_Formalism_L2_FormalSeriesBounds_VP_toAllS_mul
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_50.hex_85.Thm_Formalism_L2_FormalSeriesBounds_leaf_holds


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o)) (H : ∀ o, (Y.rawSelf (p o)).Hyps V)
    (Ls : LetSys C dd) (n : ℕ) (h2 : UnitSelfSt Y p) (h3 : GermLiftSelfSt Y p H) : ValEqSelfSt Y p H Ls n := by
  intro hs N pl P hP Po hQ kind hk S t ht gr hg
  obtain ⟨U, hUi, hU0, hU⟩ := h2 hs
  obtain ⟨U', hU'i, hUU⟩ := VP.intInv hUi hU0
  choose G hGi hG using fun (o : Orb) (ρ : Fin N) => h3 hs o (S o) (t o) (ht o) (gr o ρ) (hg o ρ)
  obtain ⟨co, hco, hQe⟩ := hQ
  refine ⟨∏ ρ, ev (n := n) ![pt C dd (pl (ρ, 0)), pt C dd (pl (ρ, 1))] (U' * ∏ o, G o ρ), ?_, ?_⟩
  · refine VP.IntS_prod _ fun ρ _ => ?_
    unfold ev
    refine IntS.subst (VP.cc_ptPl pl ρ) (fun q => ?_) (hU'i.mul (VP.IntS_prod _ fun o _ => hGi o ρ))
    obtain ⟨g, i⟩ := q
    fin_cases g <;> exact VP.IntS_X _
  · have hk0 : MvPowerSeries.constantCoeff ((Y.k : C) • Y.B.hL C Y.h Y.w0) = 0 := VP.cc_smul _ (VP.cc_hL Y)
    have hE1 : MvPowerSeries.constantCoeff (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0)) = 1 := by
      rw [VP.expS_eq _ hk0, VP.cc_mvExp']
    have hrow : ∀ ρ : Fin N,
        rowOf ρ (pull2 Y p (U' * ∏ o, G o ρ)) *
          rowOf ρ (pull2 Y p (∏ col : Fin 2, ev (n := 2) ![pt C dd col]
            (FB.expS C ((Y.k : C) • Y.B.hL C Y.h Y.w0)))) =
        ∏ o, MvPowerSeries.rename (VP.eAll (I := IS I0) N o)
          (rowCopy ρ (gr o ρ) * mvExp (rowCopy ρ (Y.rawSelf (p o)).hRow)) := by
      intro ρ
      rw [← VP.rowOf_mul, hU, VP.pullback_two_var_mul, VP.pullback_two_var_prod]
      have e2 : (pull2 Y p U' * ∏ o, pull2 Y p (G o ρ)) *
          (pull2 Y p U * ∏ o, toAllS (I := IS I0) o (mvExp (Y.rawSelf (p o)).hRow)) =
          ∏ o, toAllS (I := IS I0) o (gr o ρ * mvExp (Y.rawSelf (p o)).hRow) := by
        have e3 : pull2 Y p U' * pull2 Y p U = 1 := by rw [← VP.pullback_two_var_mul, hUU, VP.pullback_two_var_one]
        calc (pull2 Y p U' * ∏ o, pull2 Y p (G o ρ)) *
              (pull2 Y p U * ∏ o, toAllS (I := IS I0) o (mvExp (Y.rawSelf (p o)).hRow))
            = (pull2 Y p U' * pull2 Y p U) *
                ((∏ o, pull2 Y p (G o ρ)) * ∏ o, toAllS (I := IS I0) o (mvExp (Y.rawSelf (p o)).hRow)) := by ring
          _ = ∏ o, toAllS (I := IS I0) o (gr o ρ * mvExp (Y.rawSelf (p o)).hRow) := by
              rw [e3, one_mul, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun o _ => by rw [hG o ρ, VP.toAllS_mul]
      rw [e2, VP.rowOf_prod]
      exact Finset.prod_congr rfl fun o _ => by rw [VP.rowOf_toAllS, VP.rowCopy_mul_exp]
    have hser : pullS Y p pl ((∏ ρ, ev (n := n) ![pt C dd (pl (ρ, 0)), pt C dd (pl (ρ, 1))] (U' * ∏ o, G o ρ)) *
        FB.expS C ((Y.k : C) • ∑ b : Fin n, ev (n := n) ![pt C dd b] (Y.B.hL C Y.h Y.w0))) =
        ∏ o, MvPowerSeries.rename (VP.eAll (I := IS I0) N o)
          (∏ ρ, (rowCopy ρ (gr o ρ) * mvExp (rowCopy ρ (Y.rawSelf (p o)).hRow))) := by
      have hpl : ∀ ρ : Fin N, VP.linPull Y (MS Y p pl)
          (ev (n := n) ![pt C dd (pl (ρ, 0)), pt C dd (pl (ρ, 1))] (U' * ∏ o, G o ρ)) =
          rowOf ρ (pull2 Y p (U' * ∏ o, G o ρ)) := fun ρ => VP.pullS_plane Y p pl ρ _
      rw [VP.expS_copies, show pullS Y p pl (_ * _) = _ from VP.linPull_mul Y _ _ _,
        show VP.linPull Y (MS Y p pl) (∏ b : Fin n, _) = _ from VP.pullS_exp Y p pl _ hE1,
        VP.linPull_prod, Finset.prod_congr rfl fun ρ _ => hpl ρ,
        ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun ρ _ => hrow ρ, Finset.prod_comm]
      exact Finset.prod_congr rfl fun o _ => (map_prod _ _ _).symm
    unfold FBChart.nab nabValN
    rw [VP.logCoordG Y (MS Y p pl) (Ls.cp n) (Ls.uv n) P co
      (fun ℓ hℓ b i => VP.hco_of_img Y p pl (Ls.cp n) (Ls.uv n) ℓ (co ℓ) (hco ℓ hℓ) b i), ← hQe]
    rw [show VP.linPull Y (MS Y p pl) _ = _ from hser, VP.jet_orb]
    exact Finset.prod_congr rfl fun o _ =>
      leaf_holds C V d (fun _ => I0 o) (Fin 2 × Fin dd) (Y.rawSelf (p o)) (H o) N (Po o) (kind o) (hk o) (gr o)
end Formalism.L2.FormalSeriesBounds
