-- Prove2me | solution 1 for GlobalTheory.Port.chi_fin_of_glevH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:21:40.489837+00:00
-- url     : https://prove2.me/submissions/94d0aa9c-cb3b-4241-89bd-9118e0508990

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_b5.hex_89.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FinIdx
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ChiFinOfGlevH
import Theorems.hex_73.hex_63.Thm_GlobalTheory_Port_finite_glk
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_df.hex_5a.Thm_Formalism_L2_G_finite_setOf_mem_asIdeal
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_78.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_prod_pos
import Theorems.hex_91.hex_df.Thm_PI_OpWords_WeightedHomogeneousPolynomialDifferentialWords_chi_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.ChartsLv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}
open Classical
namespace GlobalTheory.Port
theorem _root_.solution {S : StepLevel F E σ J T f bad} {G : GLoc F E σ gp}
    {H : ∀ (a : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp a : 𝓞 F) ∈ v.asIdeal → Subgroup (GL (Fin n) (kv F v))}
    {lam : ∀ a v h, H a v h →* ℂˣ} (L : GLevH S G H lam) (hgp : ∀ a, gp a ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ κ, S.chi κ ^ m = 1 := by
  have hfin : ∀ a, {v : HeightOneSpectrum (𝓞 F) | (gp a : 𝓞 F) ∈ v.asIdeal}.Finite :=
    fun a => Formalism.L2.G.finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 (hgp a))
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), 0 < Nat.card (GL (Fin n) (kv F v)) := fun v =>
    haveI := finite_glk (n := n) v
    Nat.card_pos
  refine ⟨∏ a : Fin 2, ∏ v ∈ (hfin a).toFinset, Nat.card (GL (Fin n) (kv F v)),
    Finset.prod_pos fun a _ => Finset.prod_pos fun v _ => hN v, fun κ => ?_⟩
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, L.chi_eq κ, Units.val_one, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun a _ => ?_
  have hsup : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => ∏ᶠ (h : (gp a : 𝓞 F) ∈ v.asIdeal),
      (((lam a v h (L.red a v h κ) : ℂˣ) : ℂ))⁻¹) ⊆ ((hfin a).toFinset : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v hv
    rw [Function.mem_mulSupport, finprod_eq_dif] at hv
    by_cases h : (gp a : 𝓞 F) ∈ v.asIdeal
    · exact Finset.mem_coe.2 ((Set.Finite.mem_toFinset (hfin a)).2 h)
    · rw [dif_neg h] at hv
      exact absurd rfl hv
  rw [finprod_eq_prod_of_mulSupport_subset _ hsup, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun v hv => ?_
  have h : (gp a : 𝓞 F) ∈ v.asIdeal := (Set.Finite.mem_toFinset (hfin a)).1 hv
  rw [finprod_eq_dif, dif_pos h]
  have hd : Nat.card (GL (Fin n) (kv F v)) ∣ ∏ a : Fin 2, ∏ v ∈ (hfin a).toFinset, Nat.card (GL (Fin n) (kv F v)) :=
    (Finset.dvd_prod_of_mem _ hv).trans (Finset.dvd_prod_of_mem (fun a : Fin 2 => ∏ v ∈ (hfin a).toFinset, Nat.card (GL (Fin n) (kv F v)))
      (Finset.mem_univ a))
  obtain ⟨q, hq⟩ := hd
  have h1 : (L.red a v h κ) ^ Nat.card (GL (Fin n) (kv F v)) = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    have := finite_glk (n := n) v
    exact pow_card_eq_one'
  have h2 : ((lam a v h (L.red a v h κ) : ℂˣ) : ℂ) ^ Nat.card (GL (Fin n) (kv F v)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, h1, map_one, Units.val_one]
  rw [hq, inv_pow, pow_mul, h2, one_pow, inv_one]
end GlobalTheory.Port
