-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.gmap_lequiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:23:35.448915+00:00
-- url     : https://prove2.me/submissions/030920be-f725-4298-a2b6-0d021539159f

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan
import Theorems.hex_88.hex_33.Thm_Formalism_L2_SG_Pf_Act_lequiv_apply
import Theorems.hex_3c.hex_44.Thm_Formalism_L2_SG_Pf_Act_lequiv_isom
import Theorems.hex_b1.hex_7a.Thm_P2M_Formalism_L2_SG_Pf_Act_mem_dual__c1883f828dec
import Theorems.hex_7d.hex_29.Thm_Formalism_L2_SG_Pf_Act_int_of_unimod
import Theorems.hex_a3.hex_03.Thm_Formalism_L2_SG_Pf_Act_lmap_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {e f : Fin r → S.V}
variable (hee : ∀ a b, S.hT (e a) (e b) = 0) (hff : ∀ a b, S.hT (f a) (f b) = 0)
  (hef : ∀ a b, S.hT (e a) (f b) = if a = b then 1 else 0)
  {δ : S.V ≃ₗ[E] S.V} (hδ : δ ∈ Formalism.HermitianLatticesTheory.isom S.hT)
  (hX : ∀ x ∈ Submodule.span E (Set.range e), δ x ∈ Submodule.span E (Set.range e))
  (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E) {Λ L : Submodule (𝓞 E) S.V}
  (hΛ : Λ = latSpan aa e ⊔ L ⊔ latSpan (fun a => (aa a)⁻¹) f)
  (hLp : ∀ x ∈ L, ∀ a, S.hT (e a) x = 0 ∧ S.hT (f a) x = 0) (hU : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
  (hδ1 : ∀ x ∈ latSpan aa e, δ x ∈ Λ) (hδ2 : ∀ x ∈ latSpan aa e, δ.symm x ∈ Λ)
include hee hff hef hδ hX hΛ hLp hU hδ1 hδ2
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution : Formalism.HermitianLatticesTheory.gmap (lequiv hee hff hef hδ hX) Λ = Λ := by
  ext x
  rw [mem_gmap_iff]
  constructor
  · intro h
    have := lmap_mem hee hff hef hδ hX aa hΛ hLp hU hδ1 hδ2 _ h
    rwa [← lequiv_apply hee hff hef hδ hX, LinearEquiv.apply_symm_apply] at this
  · intro hx
    have hd : (lequiv hee hff hef hδ hX).symm x ∈ Formalism.HermitianLatticesTheory.dual S.hT Λ := by
      refine mem_dual'.2 fun w hw => ?_
      rw [← lequiv_isom hee hff hef hδ hX w, LinearEquiv.apply_symm_apply]
      exact int_of_unimod hU (lmap_mem hee hff hef hδ hX aa hΛ hLp hU hδ1 hδ2 w hw) hx
    rwa [hU] at hd
end Formalism.L2.SG.Pf.Act
