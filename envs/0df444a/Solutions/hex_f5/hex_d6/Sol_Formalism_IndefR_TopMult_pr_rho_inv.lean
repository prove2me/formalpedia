-- Prove2me | solution 1 for Formalism.IndefR.TopMult.pr_rho_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:57:40.327486+00:00
-- url     : https://prove2.me/submissions/1346c525-bfca-49f9-bacd-a1733fbca89c

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
import Theorems.hex_1c.hex_72.Thm_Formalism_IndefR_TopMult_ginf_mem_closure
import Theorems.hex_45.hex_fe.Thm_Formalism_IndefR_TopMult_rho_inv_mul
import Theorems.hex_75.hex_86.Thm_Formalism_IndefR_TopMult_rho_mul_inv
import Theorems.hex_3b.hex_9a.Thm_Formalism_IndefR_TopMult_evL_tprod
import Theorems.hex_dd.hex_50.Thm_Formalism_IndefR_TopMult_evL_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : DSModel V S) (c : CoefA V)
  (pr : c.W →ₗ[ℂ] SmT M →ₗ[ℂ] ℂ)
variable {θ M c pr}
variable {J' : Subgroup (Bridge.Gf V)} {χ' : J' →* ℂˣ} {F : Bridge.Gf V → c.W}
open Classical
namespace Formalism.IndefR.TopMult
theorem _root_.solution (hpr : IsDualPair θ M c pr) (hθ : IsInfFam θ) (hst : SmStable M) {J : Set (GA D V)}
    {χ : GA D V → ℂ} {T : MMap M} (hT : IsMultMap θ M J χ T) :
    ∀ a ∈ GinfC V, ∀ x (w : c.W), pr w = evL T x → pr (c.ρ a⁻¹ w) = evL T (x * a) := by
  intro a ha
  refine Submonoid.closure_induction
    (motive := fun a _ => ∀ x (w : c.W), pr w = evL T x → pr (c.ρ a⁻¹ w) = evL T (x * a))
    ?_ ?_ ?_ (ginf_mem_closure hθ ha)
  · rintro _ ⟨τ, g, hg, rfl⟩ x w hw
    apply evL_ext
    intro v
    let u : M.sm τ := ⟨M.rep τ g (v τ), hst τ g hg _ (v τ).2⟩
    have h1 := hpr.2 τ g hg (c.ρ (atTau θ V τ g)⁻¹ w) v u rfl
    rw [rho_mul_inv] at h1
    rw [← h1, hw, evL_tprod]
    have h2 := congrFun (hT.equiv τ g hg v u rfl) x
    rw [h2]; rfl
  · intro x w hw
    rw [inv_one, map_one, mul_one]; exact hw
  · intro a b _ _ iha ihb x w hw
    rw [rho_inv_mul, ← mul_assoc]
    exact ihb _ _ (iha x w hw)
end Formalism.IndefR.TopMult
