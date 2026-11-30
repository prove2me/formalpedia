-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:51.942652+00:00
-- url     : https://prove2.me/submissions/c52bb314-eed0-4ba3-a890-6b9a28e6bd81

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev
import Theorems.hex_91.hex_78.Thm_Formalism_MainNotions_V_Pf_V2_Calc_isNoetherianRing_of_std
import Theorems.hex_ae.hex_6f.Thm_Formalism_MainNotions_V_Pf_V2_Calc_ker_hom
import Theorems.hex_1e.hex_77.Thm_Formalism_MainNotions_V_Pf_V2_Calc_smul_strict
import Theorems.hex_ce.hex_39.Thm_Formalism_MainNotions_V_Pf_V2_Calc_exists_prime_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (hGr : RuleGr) (X : HidaSetting k) (F : X.Mod) (hF : F.IsGr X.𝒜)
    (N : Submodule X.R F.M) (hN : F.IsHomSub N) (hne : N ≠ ⊤) :
    ∃ (N' : Submodule X.R F.M) (𝔮 : Ideal X.R) (d : Deg k), N < N' ∧ F.IsHomSub N' ∧
      𝔮.IsPrime ∧ 𝔮.IsHomogeneous X.𝒜 ∧ F.Ann ≤ 𝔮 ∧
      Nonempty (SES (F.sub N) (F.sub N') (((GMod.self X.𝒜).quo 𝔮).shift d)) := by
  have : IsNoetherianRing X.R := isNoetherianRing_of_std X.𝒜 X.std
  have hG : (F.quo N).IsGr X.𝒜 := ((hGr k X F hF).1 N hN).2
  have : Nontrivial (F.quo N).M := (Submodule.Quotient.nontrivial_iff (p := N)).2 hne
  obtain ⟨d, xb, hxb, hprime⟩ := exists_prime_ker X.𝒜 hG
  have hhom := ker_hom X.𝒜 hG hxb
  have hstrict := smul_strict X.𝒜 hG hxb
  obtain ⟨x, hx, rfl⟩ := hxb
  change x ∈ F.gr d at hx
  set xb : F.M ⧸ N := N.mkQ x with hxbdef
  let φ : X.R →ₗ[X.R] F.M ⧸ N := LinearMap.toSpanSingleton X.R (F.M ⧸ N) xb
  change Ideal.IsPrime (LinearMap.ker φ) at hprime
  change Ideal.IsHomogeneous X.𝒜 (LinearMap.ker φ) at hhom
  let N' : Submodule X.R F.M := N ⊔ Submodule.span X.R {x}
  have hxN' : x ∈ N' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hNN' : N ≤ N' := le_sup_left
  have hrange : ∀ y : N', (N.mkQ ∘ₗ N'.subtype) y ∈ LinearMap.range φ := by
    rintro ⟨y, hy⟩
    obtain ⟨n, hn, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine ⟨a, ?_⟩
    show a • N.mkQ x = N.mkQ (n + a • x)
    rw [map_add, map_smul, (Submodule.Quotient.mk_eq_zero N).2 hn |> (show N.mkQ n = 0 from ·),
      zero_add]
  let g : N' →ₗ[X.R] X.R ⧸ LinearMap.ker φ :=
    (φ.quotKerEquivRange.symm : LinearMap.range φ →ₗ[X.R] X.R ⧸ LinearMap.ker φ) ∘ₗ
      (LinearMap.codRestrict (LinearMap.range φ) (N.mkQ ∘ₗ N'.subtype) hrange)
  have key : ∀ (y : N') (a : X.R), N.mkQ (y : F.M) = a • xb →
      g y = (LinearMap.ker φ).mkQ a := by
    intro y a hya
    show φ.quotKerEquivRange.symm _ = _
    rw [LinearEquiv.symm_apply_eq]
    apply Subtype.ext
    show N.mkQ (y : F.M) = φ a
    rw [hya]
    exact (LinearMap.toSpanSingleton_apply X.R (F.M ⧸ N) xb a).symm
  refine ⟨N', LinearMap.ker φ, d, ?_, ?_, hprime, hhom, ?_, ⟨?_⟩⟩
  · refine lt_of_le_of_ne hNN' ?_
    intro heq
    have hxN : x ∈ N := heq ▸ hxN'
    apply hprime.ne_top
    rw [Ideal.eq_top_iff_one, LinearMap.mem_ker]
    show (1 : X.R) • N.mkQ x = 0
    rw [one_smul]
    exact (Submodule.Quotient.mk_eq_zero N).2 hxN
  · apply le_antisymm
    · refine sup_le ?_ ?_
      · exact (show N = Submodule.span X.R {x | x ∈ N ∧ ∃ m, x ∈ F.gr m} from hN).le.trans
          (Submodule.span_mono (fun y hy => ⟨hNN' hy.1, hy.2⟩))
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨hxN', d, hx⟩
    · exact Submodule.span_le.2 (fun y hy => hy.1)
  · intro a ha
    rw [LinearMap.mem_ker]
    show a • N.mkQ x = 0
    rw [← map_smul, Module.mem_annihilator.1 ha x, map_zero]
  · refine
      { f := Submodule.inclusion hNN'
        g := g
        inj := Submodule.inclusion_injective hNN'
        surj := ?_
        exact := ?_
        f_gr := ?_
        g_gr := ?_ }
    · intro q
      obtain ⟨a, rfl⟩ := (LinearMap.ker φ).mkQ_surjective q
      exact ⟨⟨a • x, N'.smul_mem a hxN'⟩, key _ a (map_smul _ _ _)⟩
    · intro (y : N')
      constructor
      · intro hy
        have h0 : LinearMap.codRestrict (LinearMap.range φ) (N.mkQ ∘ₗ N'.subtype) hrange y = 0 :=
          (LinearEquiv.map_eq_zero_iff φ.quotKerEquivRange.symm).1 hy
        have h1 : N.mkQ (y : F.M) = 0 := congrArg Subtype.val h0
        have h2 : (y : F.M) ∈ N := (Submodule.Quotient.mk_eq_zero N).1 h1
        exact ⟨⟨y, h2⟩, Subtype.ext rfl⟩
      · rintro ⟨n, rfl⟩
        have h1 : N.mkQ ((Submodule.inclusion hNN' n : N') : F.M) = (0 : X.R) • xb := by
          rw [zero_smul]
          exact (Submodule.Quotient.mk_eq_zero N).2 n.2
        have h2 := key _ 0 h1
        rw [map_zero] at h2
        exact h2
    · intro m
      ext y
      exact Iff.rfl
    · intro m
      apply le_antisymm
      · rintro _ ⟨(a : X.R), ha, rfl⟩
        refine ⟨⟨a • x, N'.smul_mem a hxN'⟩, ?_, key _ a (map_smul _ _ _)⟩
        show a • x ∈ F.gr m
        have h1 := hF.smul_mem ha hx
        rwa [sub_add_cancel] at h1
      · rintro _ ⟨(y : N'), hy, rfl⟩
        obtain ⟨a, ha⟩ := hrange y
        have hy' : (y : F.M) ∈ F.gr m := hy
        have h1 : a • xb ∈ (F.quo N).gr m := ⟨(y : F.M), hy', ha.symm⟩
        obtain ⟨a', ha', h2⟩ := hstrict a m h1
        exact ⟨a', ha', (key y a' (ha.symm.trans h2.symm)).symm⟩
end Formalism.MainNotions.V.Pf.V2.Calc
