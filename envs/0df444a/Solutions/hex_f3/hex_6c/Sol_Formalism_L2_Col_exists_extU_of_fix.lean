-- Prove2me | solution 1 for Formalism.L2.Col.exists_extU_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:27.541892+00:00
-- url     : https://prove2.me/submissions/0ba00244-a541-4827-975e-29d8bab55d03

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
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
theorem _root_.solution (γ : UF E (n + 1)) (h : γ.1 (eLast E n) = eLast E n) :
    ∃ γ' : UF E n, γ = extU γ' := by
  have hlast : ∀ (g : UF E (n + 1)), g.1 (eLast E n) = eLast E n → ∀ x : Sp E n,
      g.1 (incl E n x) (Fin.last n) = 0 := by
    intro g hg x
    have h1 := g.2 (eLast E n) (incl E n x)
    rw [hg, hStd_succ, hStd_succ] at h1
    simpa using h1
  have hinv : γ⁻¹.1 (eLast E n) = eLast E n := by
    change γ.1.symm (eLast E n) = eLast E n
    rw [LinearEquiv.symm_apply_eq, h]
  have hincl : ∀ (g : UF E (n + 1)), g.1 (eLast E n) = eLast E n → ∀ x : Sp E n,
      g.1 (incl E n x) = incl E n (initL E n (g.1 (incl E n x))) := by
    intro g hg x
    apply sp_ext
    · simp
    · rw [hlast g hg x, incl_last]
  let A : Sp E n →ₗ[E] Sp E n := (initL E n).comp ((γ.1 : Sp E (n + 1) →ₗ[E] _).comp (incl E n))
  let B : Sp E n →ₗ[E] Sp E n :=
    (initL E n).comp ((γ⁻¹.1 : Sp E (n + 1) →ₗ[E] _).comp (incl E n))
  have hA : ∀ x, A x = initL E n (γ.1 (incl E n x)) := fun _ => rfl
  have hB : ∀ x, B x = initL E n (γ⁻¹.1 (incl E n x)) := fun _ => rfl
  have hAB : A.comp B = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, hA, hB, ← hincl γ⁻¹ hinv x]
    change initL E n (γ.1 (γ.1.symm (incl E n x))) = x
    simp
  have hBA : B.comp A = LinearMap.id := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, hA, hB, ← hincl γ h x]
    change initL E n (γ.1.symm (γ.1 (incl E n x))) = x
    simp
  let g' : Sp E n ≃ₗ[E] Sp E n := LinearEquiv.ofLinearMap A B hAB hBA
  have hg' : ∀ x, g' x = initL E n (γ.1 (incl E n x)) := fun _ => rfl
  have hU : g' ∈ UF E n := by
    intro x y
    have h1 := γ.2 (incl E n x) (incl E n y)
    rw [hStd_succ, hStd_succ, hlast γ h x, hlast γ h y] at h1
    simpa [hg'] using h1
  refine ⟨⟨g', hU⟩, ?_⟩
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change γ.1 x = extE g' x
  conv_lhs => rw [sp_decomp x, map_add, map_smul, h, hincl γ h]
  apply sp_ext
  · rw [initL_extE, hg', map_add, map_smul]
    simp
  · rw [extE_last]
    simp
end Formalism.L2.Col
