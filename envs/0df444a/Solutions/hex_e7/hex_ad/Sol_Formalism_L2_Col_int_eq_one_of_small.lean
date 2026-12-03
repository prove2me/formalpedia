-- Prove2me | solution 1 for Formalism.L2.Col.int_eq_one_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:42.705278+00:00
-- url     : https://prove2.me/submissions/788aebb0-343f-4ef5-a3fd-b14e4b3d8c38

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution {c : 𝓞 E}
    (hc : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ (algebraMap (𝓞 E) E c)‖ ≤ 1)
    (hP : ∀ P ∈ ST, c - 1 ∈ P.asIdeal)
    (hbig : 2 ^ Module.finrank ℚ E < ∏ P ∈ ST, Ideal.absNorm P.asIdeal) : c = 1 := by
  classical
  by_contra hne
  have hr : c - 1 ≠ 0 := sub_ne_zero.2 hne
  have hbase : (↑ST : Set (HeightOneSpectrum (𝓞 E))).Pairwise
      (Function.onFun IsCoprime fun Q => Q.asIdeal) := by
    intro Q _ Q' _ hne
    change IsCoprime Q.asIdeal Q'.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne Q.isMaximal Q'.isMaximal
      fun h => hne (HeightOneSpectrum.ext h)
  have h1 : ∏ Q ∈ ST, Q.asIdeal ∣ Ideal.span {c - 1} :=
    Finset.prod_dvd_of_coprime hbase fun Q hQ => by
      rw [Ideal.dvd_span_singleton]
      exact hP Q hQ
  have h2 := map_dvd Ideal.absNorm h1
  rw [map_prod] at h2
  have h3 : Ideal.absNorm (Ideal.span {c - 1}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hr
  have h4 := Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2
  have h5 : (Ideal.absNorm (Ideal.span {c - 1}) : ℝ) ≤ 2 ^ Module.finrank ℚ E := by
    rw [Ideal.absNorm_span_singleton]
    have e1 : ((Algebra.norm ℤ (c - 1)).natAbs : ℝ) =
        ‖algebraMap ℚ ℂ (Algebra.norm ℚ (algebraMap (𝓞 E) E (c - 1)))‖ := by
      have e0 : Algebra.norm ℚ (algebraMap (𝓞 E) E (c - 1)) = ((Algebra.norm ℤ (c - 1) : ℤ) : ℚ) :=
        (Algebra.coe_norm_int (c - 1)).symm
      rw [e0, Nat.cast_natAbs]
      simp
    rw [e1, Algebra.norm_eq_prod_embeddings, norm_prod, ← AlgHom.card ℚ E ℂ, ← Finset.card_univ,
      ← Finset.prod_const]
    refine Finset.prod_le_prod (fun σ _ => norm_nonneg _) fun σ _ => ?_
    rw [map_sub, map_sub, map_one, map_one]
    calc ‖σ (algebraMap (𝓞 E) E c) - 1‖ ≤ ‖σ (algebraMap (𝓞 E) E c)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith [hc σ]
      _ = 2 := by norm_num
  have h6 : (Ideal.absNorm (Ideal.span {c - 1})) ≤ 2 ^ Module.finrank ℚ E := by exact_mod_cast h5
  omega
end Formalism.L2.Col
