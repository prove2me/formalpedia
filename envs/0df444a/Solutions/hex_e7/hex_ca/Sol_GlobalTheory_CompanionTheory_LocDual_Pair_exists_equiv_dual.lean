-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Pair.exists_equiv_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:42:05.863459+00:00
-- url     : https://prove2.me/submissions/ceaa6415-f66f-4646-b327-68c4290408fd

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_41.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesMulInvariantsDiscrete
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_e4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CyclotomicTwistFiniteModuleCocycle
import Theorems.hex_36.hex_2f.Thm_GlobalTheory_CocycleCount_card_linear_le
import Theorems.hex_22.hex_cc.Thm_GlobalTheory_ZModDual_card_dual_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Pair
namespace GlobalTheory.CompanionTheory.LocDual.Pair
theorem _root_.solution {n : ℕ} [NeZero n] {M : Type} [AddCommGroup M] [Module (ZMod n) M] [Finite M]
    {M' : Type} [AddCommGroup M'] [Module (ZMod n) M'] [Finite M'] (P : M →+ M' →+ ZMod n)
    (h1 : ∀ x, (∀ y, P x y = 0) → x = 0) (h2 : ∀ y, (∀ x, P x y = 0) → y = 0) :
    ∃ e : M' ≃+ ReciprocityTheory.Gal.TDual (ZMod n) M, ∀ y x, e y x = P x y := by
  classical
  have hfin : ∀ (A : Type) [AddCommGroup A] [Module (ZMod n) A] [Finite A],
      Finite (Module.Dual (ZMod n) A) := fun A _ _ _ => (GlobalTheory.CocycleCount.card_linear_le n A).1
  let f : M' →+ Module.Dual (ZMod n) M :=
    { toFun := fun y => (P.flip y).toZModLinearMap n
      map_zero' := LinearMap.ext fun x => by
        show P x 0 = 0
        exact map_zero (P x)
      map_add' := fun y y' => LinearMap.ext fun x => by
        show P x (y + y') = P x y + P x y'
        exact map_add (P x) y y' }
  let g : M → Module.Dual (ZMod n) M' := fun x => (P x).toZModLinearMap n
  have hf : Function.Injective f := by
    intro y y' hyy
    have hyx : ∀ x, P x (y - y') = 0 := by
      intro x
      have hx := LinearMap.congr_fun hyy x
      change P x y = P x y' at hx
      rw [map_sub, hx, sub_self]
    exact sub_eq_zero.1 (h2 _ hyx)
  have hg : Function.Injective g := by
    intro x x' hxx
    have hxy : ∀ y, P (x - x') y = 0 := by
      intro y
      have hy := LinearMap.congr_fun hxx y
      change P x y = P x' y at hy
      rw [map_sub, AddMonoidHom.sub_apply, hy, sub_self]
    exact sub_eq_zero.1 (h1 _ hxy)
  haveI := hfin M
  haveI := hfin M'
  have c1 := Nat.card_le_card_of_injective f hf
  have c2 := Nat.card_le_card_of_injective g hg
  rw [GlobalTheory.ZModDual.card_dual_eq] at c1 c2
  have hb : Function.Bijective f :=
    hf.bijective_of_nat_card_le (by rw [GlobalTheory.ZModDual.card_dual_eq]; exact c2)
  exact ⟨AddEquiv.ofBijective f hb, fun y x => rfl⟩
end GlobalTheory.CompanionTheory.LocDual.Pair
