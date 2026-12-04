-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieEta.t_factor_product_of_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:01:41.269481+00:00
-- url     : https://prove2.me/submissions/5f6f129b-c625-4f27-b3d4-93bd10df657e

import Mathlib
import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieFD
import Definitions.hex_69.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocModel
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlpBoundHolds
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_78.hex_ff.Thm_Formalism_L2_SG_Pf_AlTie_absNorm_plEquiv
import Theorems.hex_52.hex_40.Thm_Formalism_L2_SG_Pf_AlTie_natCast_mem_plEquiv
import Theorems.hex_0d.hex_6a.Thm_Formalism_L2_SG_TypedSets_finite_over
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieEta
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.AlTieEta
theorem _root_.solution (hη : EtaF X) (u : D.what₂.Word) : Formalism.L2.SG.Pf.AlTieFD.LocalFactorProduct X u := by
  set f : HeightOneSpectrum (𝓞 X.B.I.F) → ℝ := fun v => if (((D.mem u).A.T : ℕ) : 𝓞 X.B.I.F) ∈ v.asIdeal then
      1 - ((Formalism.L2.SG.LocVol.etaV (E := X.B.I.E) v : ℤ) : ℝ) ^ D.R.k / ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ D.R.k
    else 1 with hfdef
  set h : {𝔭 : Ideal (𝓞 D.host.F) // 𝔭.IsMaximal} → ℝ := fun 𝔭 =>
    if (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ 𝔭.1 then
      1 - Formalism.HermitianLattices.Ext.L3.etaF D.host.E D.host.F 𝔭.1 ^ D.R.k * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(D.R.k : ℤ)) else 1
    with hhdef
  have hfin : Multipliable f := by
    apply multipliable_of_finite_mulSupport
    refine (Formalism.L2.SG.TypedSets.finite_over X.B.I.F ((D.mem u).A.T) (D.mem u).A.T_prime.ne_zero).subset ?_
    intro v hv
    by_contra hc
    exact (Function.mem_mulSupport.1 hv) (if_neg hc)
  have hfh : f = h ∘ maxEquiv X := by
    funext v
    show _ = if (((D.mem u).A.T : ℕ) : 𝓞 D.host.F) ∈ (plEquiv X v).asIdeal then
      1 - Formalism.HermitianLattices.Ext.L3.etaF D.host.E D.host.F (plEquiv X v).asIdeal ^ D.R.k *
        (Ideal.absNorm (plEquiv X v).asIdeal : ℝ) ^ (-(D.R.k : ℤ)) else 1
    rw [hfdef]
    beta_reduce
    rw [natCast_mem_plEquiv]
    split_ifs
    · rw [← hη v, absNorm_plEquiv, zpow_neg, zpow_natCast, div_eq_mul_inv]
    all_goals rfl
  show HasProd f (∏' 𝔭, h 𝔭)
  rw [hfh] at hfin ⊢
  exact (maxEquiv X).hasProd_iff.2 ((maxEquiv X).multipliable_iff.1 hfin).hasProd
end Formalism.L2.SG.Pf.AlTieEta
