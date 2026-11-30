-- Prove2me | solution 1 for Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU.unitId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:45:17.175925+00:00
-- url     : https://prove2.me/submissions/db6e075d-7be2-424d-a394-532dfb7383f3

import Definitions.hex_3c.hex_23.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_UnitIdSt
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_6b.hex_13.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpGUPf
import Theorems.hex_dc.hex_d9.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_const_coeff_pair_form_zero
import Theorems.hex_0a.hex_83.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_g_hL
import Theorems.hex_73.hex_fd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGU_generic
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_4a.hex_02.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_subst_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
open NumberField MvPowerSeries
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FB)
namespace Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
theorem _root_.solution : UnitIdSt := by
  intro E _ _ _ H Dw l Xo c _ hs S _ _ _ y C φ hφ hact a
  have hsub : HasSubst fun p : Fin 1 × Fin C.d => φ p.2 := hasSubst_of_constantCoeff_zero fun p => hφ.const p.2
  let σ : PS S 1 C.d →ₐ[S] _ := substAlgHom (R := S) hsub
  have hσ : ∀ f, σ f = subst (fun p : Fin 1 × Fin C.d => φ p.2) f := fun f => congrFun (coe_substAlgHom hsub) f
  have pa : ∀ b, φa c φ b = fun j => σ (C.B.A.act b j) := fun b => funext fun j => ((hσ _).trans (hact b j)).symm
  have p1 : φ = fun j => σ (C.B.A.act 1 j) := funext fun j => by
    rw [C.B.A.one_act, hσ]; exact (subst_X hsub ((0 : Fin 1), j)).symm
  have at' : ∀ {m} (b : Fin m → Q S C.d 1) (f : PS S m C.d), σ (sb b f) = subst (fun p : Fin m × Fin C.d => σ ((b p.1).1 p.2)) f :=
    fun b f => by
      rw [hσ, sb_apply, ev, subst_comp_subst_apply (czQ b).hasSubst hsub]; simp only [hσ]
  have ex : ∀ b, σ (FB.expS S (-sb ![AQ C.B.A b] (C.B.hL S C.h H.w0))) =
      FB.expS S (-(compL (fun j => σ (C.B.A.act b j)) (C.B.hL S C.h H.w0))) := fun b => by
    have c0 : constantCoeff (-sb ![AQ C.B.A b] (C.B.hL S C.h H.w0)) = 0 := by rw [g_hL, map_neg, const_coeff_pair_form_zero C.B C.gauge, neg_zero]
    rw [hσ, FB.expS, TB.WickVanishing.subst_exp _ (fun p => hφ.const p.2) c0, ← hσ, map_neg, at']
    exact congrArg (fun q => FB.expS S (-subst q (C.B.hL S C.h H.w0))) (funext fun ⟨i, j⟩ => by fin_cases i; rfl)
  have a2 : ∀ b b' f, σ (E2 f (AQ C.B.A b) (AQ C.B.A b')) =
      atP ![fun j => σ (C.B.A.act b j), fun j => σ (C.B.A.act b' j)] f := fun b b' f =>
    (at' _ f).trans (congrArg (subst · f) (funext fun ⟨i, j⟩ => by fin_cases i <;> rfl))
  have a3 : ∀ b b' b'' f, σ (E3 f (AQ C.B.A b) (AQ C.B.A b') (AQ C.B.A b'')) =
      atP ![fun j => σ (C.B.A.act b j), fun j => σ (C.B.A.act b' j), fun j => σ (C.B.A.act b'' j)] f := fun b b' b'' f =>
    (at' _ f).trans (congrArg (subst · f) (funext fun ⟨i, j⟩ => by fin_cases i <;> rfl))
  have := congrArg σ (generic C.B C.gauge H.w0 a)
  simp only [map_mul, map_pow, ex, a2, a3, ← pa, hs] at this
  rwa [pa 1, ← p1] at this
end Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGU
