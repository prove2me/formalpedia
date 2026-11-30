-- Prove2me | solution 1 for GlobalTheory.LawLog.exists_logFGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:13:19.961499+00:00
-- url     : https://prove2.me/submissions/c12c2b96-0783-477f-855d-11785c56a9c1

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Theorems.hex_b9.hex_17.Thm_GlobalTheory_LawLog_cc_twoVars
import Theorems.hex_53.hex_4d.Thm_GlobalTheory_LawLog_cc_oneVar
import Theorems.hex_f3.hex_7a.Thm_GlobalTheory_LawLog_hs_twoVars
import Theorems.hex_52.hex_b0.Thm_GlobalTheory_LawLog_hs_oneVar
import Theorems.hex_05.hex_96.Thm_GlobalTheory_LawLog_coeff_single_oneVar
import Theorems.hex_47.hex_fb.Thm_GlobalTheory_LawLog_subst_oneVar
import Theorems.hex_33.hex_18.Thm_GlobalTheory_LawLog_add_pt
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_60.hex_3f.Thm_GlobalTheory_FormalLog_logSt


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
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
variable {k : Type} [CommRing k] {d : ℕ}
namespace GlobalTheory.LawLog
theorem _root_.solution :
  (∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (R : Type) [CommRing R] [Algebra R C], (∀ r : R, IsIntV v (algebraMap R C r)) →
    ∀ (d : ℕ) (G : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ.FGLaw R d), ∃ L : LogFGL v d, ∀ a,
      L.F a = subst (fun q : Fin 2 × Fin d => (X (if q.1 = 0 then Sum.inl q.2 else Sum.inr q.2) : MvPowerSeries (Fin d ⊕ Fin d) C))
        (MvPowerSeries.map (algebraMap R C) (G.F a))) := by
  intro C _ _ v R _ _ hR d G
  set G' : FGLaw C d := GlobalTheory.FBMap.mapLaw (algebraMap R C) G with hG'
  obtain ⟨ℓ, h0, h1, hadd⟩ := GlobalTheory.FormalLog.logSt C d G'
  rw [add_pt] at hadd
  refine ⟨{ lg := fun a => subst (oneVar C d) (ℓ a)
            lg_const := fun a => constantCoeff_subst_eq_zero hs_oneVar cc_oneVar (h0 a)
            lg_lin := fun a b => ?_
            F := fun a => subst (twoVars C d) (G'.F a)
            F_int := fun a α => ?_
            F_const := fun a => constantCoeff_subst_eq_zero hs_twoVars cc_twoVars (G'.const a)
            lg_F := fun a => ?_ }, fun a => rfl⟩
  · rw [coeff_single_oneVar]
    have := congrFun (congrFun h1 a) b
    rw [Matrix.one_apply] at this
    exact this
  · have e : subst (twoVars C d) (G'.F a) =
        MvPowerSeries.map (algebraMap R C) (subst (twoVars R d) (G.F a)) := by
      rw [MvPowerSeries.map_subst hs_twoVars]
      congr 1
      funext q
      simp [twoVars]
    rw [e, coeff_map]
    exact hR _
  · have hp : ∀ (j : Fin 2) i, constantCoeff (pt C (n := 2) d j i) = 0 := fun j i => by simp [pt]
    have e0 : (fun b => (X (Sum.inl b) : MvPowerSeries (Fin d ⊕ Fin d) C)) =
        fun i => subst (twoVars C d) (pt C (n := 2) d 0 i) := by
      funext i; rw [pt, subst_X hs_twoVars]; simp [twoVars]
    have e1 : (fun b => (X (Sum.inr b) : MvPowerSeries (Fin d ⊕ Fin d) C)) =
        fun i => subst (twoVars C d) (pt C (n := 2) d 1 i) := by
      funext i; rw [pt, subst_X hs_twoVars]; simp [twoVars]
    rw [e0, e1, subst_oneVar _ cc_twoVars _ G'.const, subst_oneVar _ cc_twoVars _ (hp 0),
      subst_oneVar _ cc_twoVars _ (hp 1), ← subst_add hs_twoVars]
    congr 1
    exact congrFun hadd a
end GlobalTheory.LawLog
