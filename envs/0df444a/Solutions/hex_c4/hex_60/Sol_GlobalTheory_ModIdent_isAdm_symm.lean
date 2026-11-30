-- Prove2me | solution 1 for GlobalTheory.ModIdent.isAdm_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:11:11.397173+00:00
-- url     : https://prove2.me/submissions/3d42d05b-bc65-470f-8e11-c72df4b101b1

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Theorems.hex_18.hex_9d.Thm_GlobalTheory_ModIdent_Xa_le_succ
import Theorems.hex_54.hex_d3.Thm_GlobalTheory_ModIdent_e_mem_Xa
import Theorems.hex_38.hex_87.Thm_GlobalTheory_ModIdent_exists_coeff
import Theorems.hex_f9.hex_cd.Thm_GlobalTheory_ModIdent_Xa_zero
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3c.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_Xa_zero
import Theorems.hex_2b.hex_98.Thm_Formalism_HermitianLatticeCounting_P_e_mem_Xa
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.ModIdent
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
omit [NumberField K]
namespace GlobalTheory.ModIdent
theorem _root_.solution {F F' : FlagD H r} {Λ : Submodule (𝓞 K) V} {g : 𝓞 K}
    (hl : ∀ a, lead F Λ a = lead F' Λ a) (h : IsAdm F F' Λ g) : IsAdm F' F Λ g := by
  have step : ∀ a : Fin (r + 1),
      (∀ x ∈ Λ, x ∈ F.Xa a.val → ∃ x' ∈ Λ, x' ∈ F'.Xa a.val ∧ x' - x ∈ smulLat g Λ) →
      ∀ (t : K) (x : V), x ∈ Λ → x - t • F.e a ∈ F.Xa a.val →
        ∃ x' ∈ Λ, x' - t • F'.e a ∈ F'.Xa a.val ∧ x' - x ∈ smulLat g Λ := by
    intro a ih t x hx hxt
    have ht : t ∈ lead F Λ a := by
      show t • F.e a ∈ Λ ⊔ rs (𝓞 K) (F.Xa a.val)
      exact Submodule.mem_sup.2 ⟨x, hx, -(x - t • F.e a), (F.Xa a.val).neg_mem hxt, by abel⟩
    rw [hl] at ht
    have ht' : t • F'.e a ∈ Λ ⊔ rs (𝓞 K) (F'.Xa a.val) := ht
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 ht'
    have hu' : u - t • F'.e a ∈ F'.Xa a.val := by
      rw [← huv]; simpa using hv
    obtain ⟨x₁, hx₁, h1, h2⟩ := h a t u hu hu'
    have h3 : x - x₁ ∈ F.Xa a.val := by
      have := (F.Xa a.val).sub_mem hxt h1
      simpa using this
    obtain ⟨x₂, hx₂, h4, h5⟩ := ih _ (Λ.sub_mem hx hx₁) h3
    refine ⟨u + x₂, Λ.add_mem hu hx₂, ?_, ?_⟩
    · have := (F'.Xa a.val).add_mem hu' h4
      convert this using 1; abel
    · have := (smulLat g Λ).sub_mem h5 h2
      convert this using 1; abel
  have key : ∀ n : ℕ, n ≤ r →
      ∀ x ∈ Λ, x ∈ F.Xa n → ∃ x' ∈ Λ, x' ∈ F'.Xa n ∧ x' - x ∈ smulLat g Λ := by
    intro n
    induction n with
    | zero =>
      intro _ x _ hx
      rw [Xa_zero, Submodule.mem_bot] at hx
      subst hx
      exact ⟨0, Λ.zero_mem, Submodule.zero_mem _, by simp⟩
    | succ n ih =>
      intro hn x hx hxn
      let a : Fin r := ⟨n, hn⟩
      obtain ⟨t, ht⟩ := exists_coeff F a hxn
      obtain ⟨x', hx', h1, h2⟩ := step a.castSucc (ih (Nat.le_of_succ_le hn)) t x hx ht
      refine ⟨x', hx', ?_, h2⟩
      have := (F'.Xa (n + 1)).add_mem (Xa_le_succ F' n h1)
        ((F'.Xa (n + 1)).smul_mem t (e_mem_Xa F' a (Nat.lt_succ_self n)))
      simpa using this
  exact fun a => step a (key a.val (Nat.le_of_lt_succ a.2))
end GlobalTheory.ModIdent
