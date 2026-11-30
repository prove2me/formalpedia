-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.bad_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:08:33.292123+00:00
-- url     : https://prove2.me/submissions/7c2c4fd4-f0a7-4b12-a69e-f5ec0256789d

import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_d2.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfProductFormula
import Theorems.hex_68.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_isOpen_Uw
import Theorems.hex_96.hex_96.Thm_Formalism_MainNotions_BridgeLemma_approx_gen
import Theorems.hex_d2.hex_f8.Thm_Formalism_MainNotions_BridgeLemma_psi_of_approx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped nonZeroDivisors
open Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E sig p) (δ : ∀ p, (A p).Fp)
variable {A δ}
variable (H : DiffHyp A δ)
include H
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (x : E) : {p | (A p).ιE x * algebraMap _ _ (δ p) ∉ (A p).O}.Finite := by
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 E)).FG)
  have hT : (⋃ z ∈ S, Function.mulSupport fun p => (A p).psiE ((A p).ιE (x * (z : E)))).Finite :=
    Set.Finite.biUnion S.finite_toSet (fun z _ => (H.pf _).1)
  refine hT.subset ?_
  intro p hp
  by_contra hnot
  apply hp
  have hS1 : ∀ z ∈ S, chiX A p x z = 1 := by
    intro z hz
    by_contra hne
    exact hnot (Set.mem_biUnion hz hne)
  have hall : ∀ z : 𝓞 E, chiX A p x z = 1 := by
    intro z
    have hz : z ∈ Submodule.span ℤ (S : Set (𝓞 E)) := by rw [hS]; trivial
    induction hz using Submodule.span_induction with
    | mem z hz => exact hS1 z hz
    | zero => exact AddChar.map_zero_eq_one _
    | add a b _ _ ha hb => rw [AddChar.map_add_eq_mul, ha, hb, one_mul]
    | smul n a _ ha => rw [AddChar.map_zsmul_eq_zpow, ha, one_zpow]
  refine (H.dual p _).1 fun y hy => ?_
  obtain ⟨z, hz, -⟩ := approx_gen H p
    (Function.update (fun p' => (A p').O.toAddSubgroup) p (Uw A δ p ((A p).ιE x)))
    (by
      intro p'
      by_cases hne : p' = p
      · subst hne; rw [Function.update_self]; exact isOpen_Uw H _ _
      · rw [Function.update_of_ne hne]; exact H.opn p')
    (by
      intro p'
      by_cases hne : p' = p
      · subst hne; rw [Function.update_self]; exact fun u hu => hu.1
      · rw [Function.update_of_ne hne]; exact fun u hu => hu)
    (by
      refine (Set.finite_singleton p).subset ?_
      intro p' hp'
      by_contra hne
      apply hp'
      rw [Function.update_of_ne hne]; rfl) y hy
  rw [Function.update_self] at hz
  exact psi_of_approx H p x y z hz (hall z)
end Formalism.MainNotions.BridgeLemma
