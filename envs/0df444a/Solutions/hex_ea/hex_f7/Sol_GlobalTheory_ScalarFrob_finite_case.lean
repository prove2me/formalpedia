-- Prove2me | solution 1 for GlobalTheory.ScalarFrob.finite_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:01:41.962124+00:00
-- url     : https://prove2.me/submissions/adf49767-f5a0-42a2-a374-dc2d5cd1872b

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_94.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalarStatement
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
import Theorems.hex_52.hex_43.Thm_ReciprocityTheory_Gal_cycZ_toZModPow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ScalarFrob
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {l : ℕ} [Fact l.Prime]
  {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.ScalarFrob
theorem _root_.solution (h1 : LocalFiniteness) (h2 : LocalTateDuality) (h3 : LocalEulerChar) (hA : IsPlaceOver A v)
    (hv : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) {r : ℕ} (hr : 0 < r) {M : Type} [AddCommGroup M] [Module (ZMod (l ^ r)) M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] (rho : Representation (ZMod (l ^ r)) (Dec (F := F) A) M)
    (hc : ContAction rho) (φ : Dec (F := F) A) (hφ : IsFrob A (normV v) (φ : G F Ω))
    (ha : ∀ m, rho φ m = m → m = 0) (hb : ∀ m, rho φ m = normV v • m → m = 0) :
    Subsingleton (H1 rho) ∧ Subsingleton (H2 rho) := by
  have hq : ((cycMod F Ω l r φ : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) = normV v := by
    have := cycZ_toZModPow_eq hv hA hφ.2 r
    rw [map_natCast] at this
    exact this
  have hsurj : Function.Surjective (rho φ - (normV v : ZMod (l ^ r)) • LinearMap.id : M →ₗ[ZMod (l ^ r)] M) := by
    rw [← Finite.injective_iff_surjective, injective_iff_map_eq_zero]
    intro m hm
    refine hb m ?_
    rw [LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul] at hm
    exact hm
  have hd : Subsingleton (H0 ((twDual ((cycMod F Ω l r).comp (Dec (F := F) A).subtype) rho).comp (MonoidHom.id _))) := by
    refine subsingleton_of_forall_eq 0 fun f => Subtype.ext (TDual.ext fun m => ?_)
    obtain ⟨y, rfl⟩ := hsurj m
    have e := DFunLike.congr_fun (f.2 φ) (rho φ y)
    change ((cycMod F Ω l r φ : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) * f.1 (rho φ⁻¹ (rho φ y)) = f.1 (rho φ y) at e
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, hq] at e
    let f' : M →ₗ[ZMod (l ^ r)] ZMod (l ^ r) := f.1
    change f' _ = 0
    rw [LinearMap.sub_apply, map_sub, LinearMap.smul_apply, map_smul, sub_eq_zero]
    exact e.symm
  have hH2 : Subsingleton (H2 rho) := (h2 F Ω l r M A rho v hr hA hc).2.2.2.2.1.subsingleton
  have hH0 : Subsingleton (H0 rho) := subsingleton_of_forall_eq 0 fun m => Subtype.ext (ha m.1 (m.2 φ))
  have e := (h3 F Ω l r M A rho v hr hA hc).2 hv
  have := (h1 F Ω l r M A rho v hr hA hc).2.1
  rw [Nat.card_unique (α := H0 rho), Nat.card_unique (α := H2 rho)] at e
  exact ⟨(Nat.card_eq_one_iff_unique.1 e).1, hH2⟩
end GlobalTheory.ScalarFrob
