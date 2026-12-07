-- Prove2me | solution 1 for GlobalTheory.TwistIsom.exists_semilinear_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:39.758678+00:00
-- url     : https://prove2.me/submissions/b6f1c13d-e51c-4447-ba2f-25460a1c9930

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleSystemOfLatticeMapsStatement
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Definitions.hex_c6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModNStatement
import Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModNStatement
import Definitions.hex_20.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimultaneousUnitsModNStatement
import Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleLevelMaps
import Theorems.hex_a8.hex_c9.Thm_GlobalTheory_TwistIsom_modN_iff
import Theorems.hex_46.hex_8f.Thm_GlobalTheory_TwistIsom_EF_left
import Theorems.hex_3d.hex_b4.Thm_GlobalTheory_TwistIsom_EF_congr
import Theorems.hex_69.hex_c3.Thm_GlobalTheory_TwistIsom_exists_modN
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_62.hex_33.Thm_GlobalTheory_T_compatible_system_of_lattice_maps
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.TwistIsom
namespace GlobalTheory.TwistIsom
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H) (σ : 𝓞 E ≃+* 𝓞 E), σ H.w0 = H.w0 →
  ∃ f : ℕ → D.La →+ D.La,
    (∀ n : ℕ, 0 < n → ∀ (c : 𝓞 E) (a : D.La), D.ModN n (f n (c • a) - σ c • f n a)) ∧
    (∀ n m : ℕ, 0 < n → 0 < m → ∀ a : D.La, D.ModN n (f (n * m) a - f n a)) ∧
    (∀ n : ℕ, 0 < n → ∀ a : D.La, ∃ b : D.La, D.ModN n (f n b - a)) ∧
    (∀ n : ℕ, 0 < n → ∀ a : D.La, D.ModN n (f n a) → D.ModN n a) ∧
    (∀ n : ℕ, 0 < n → ∀ a b : D.La, (n : ℤ) ∣ D.EF (f n a) (f n b) - D.EF a b) := by
  intro E _ _ _ H D σ _
  have := D.fin
  have := D.proj
  have : Module.Finite ℤ D.La := Module.Finite.trans (𝓞 E) D.La
  have : Module.IsTorsionFree ℤ D.La := Module.IsTorsionFree.trans_faithfulSMul ℤ (𝓞 E) D.La
  have : Module.Free ℤ D.La := Module.free_of_finite_type_torsion_free'
  let P : ℕ → (D.La →+ D.La) → Prop := fun n g =>
    (∀ (c : 𝓞 E) (a : D.La), D.ModN n (g (c • a) - σ c • g a)) ∧
    (∀ a : D.La, ∃ b : D.La, D.ModN n (g b - a)) ∧
    (∀ a b : D.La, (n : ℤ) ∣ D.EF (g a) (g b) - D.EF a b)
  have hmod : ∀ (n : ℕ) (g g' : D.La →+ D.La), 0 < n → P n g → (∀ a, ∃ b, g' a - g a = n • b) → P n g' := by
    intro n g g' _ ⟨h1, h2, h3⟩ hgg
    refine ⟨fun c a => ?_, fun a => ?_, fun a b => ?_⟩
    · have : g' (c • a) - σ c • g' a = (g (c • a) - σ c • g a) + (g' (c • a) - g (c • a)) -
          σ c • (g' a - g a) := by rw [smul_sub]; abel
      rw [this, modN_iff]
      exact Submodule.sub_mem _ (Submodule.add_mem _ ((modN_iff D).1 (h1 c a)) ((modN_iff D).1 (hgg _)))
        (Submodule.smul_mem _ _ ((modN_iff D).1 (hgg a)))
    · obtain ⟨b, hb⟩ := h2 a
      refine ⟨b, ?_⟩
      have : g' b - a = (g b - a) + (g' b - g b) := by abel
      rw [this, modN_iff]
      exact Submodule.add_mem _ ((modN_iff D).1 hb) ((modN_iff D).1 (hgg b))
    · rw [← sub_add_sub_cancel _ (D.EF (g a) (g b))]
      exact dvd_add (EF_congr D (hgg a) (hgg b)) (h3 a b)
  have hdiv : ∀ (n m : ℕ) (g : D.La →+ D.La), 0 < n → 0 < m → P (n * m) g → P n g := by
    intro n m g _ _ ⟨h1, h2, h3⟩
    have hr : ∀ x : D.La, D.ModN (n * m) x → D.ModN n x := fun x ⟨b, hb⟩ => ⟨m • b, by rw [hb, mul_smul]⟩
    refine ⟨fun c a => hr _ (h1 c a), fun a => ?_, fun a b => ?_⟩
    · obtain ⟨b, hb⟩ := h2 a; exact ⟨b, hr _ hb⟩
    · exact dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ (h3 a b)
  obtain ⟨f, hfP, hft⟩ := GlobalTheory.T.compatible_system_of_lattice_maps D.La P hmod hdiv (fun n hn => exists_modN H D σ n hn)
  refine ⟨f, fun n hn => (hfP n hn).1, hft, fun n hn => (hfP n hn).2.1, ?_, fun n hn => (hfP n hn).2.2⟩
  intro n hn a ha
  have hall : ∀ b, (n : ℤ) ∣ D.EF a b := by
    intro b
    have h := (hfP n hn).2.2 a b
    have h' := EF_left D ha (f n b)
    have : D.EF a b = D.EF (f n a) (f n b) - (D.EF (f n a) (f n b) - D.EF a b) := by ring
    rw [this]; exact dvd_sub h' h
  let bs := Module.Free.chooseBasis ℤ D.La
  let ψ : D.La →ₗ[ℤ] ℤ := bs.constr ℤ (fun k => D.EF a (bs k) / n)
  have hψ : n • ψ = D.EF a := by
    refine bs.ext fun k => ?_
    rw [LinearMap.smul_apply, Module.Basis.constr_basis, nsmul_eq_mul]
    exact Int.mul_ediv_cancel' (hall (bs k))
  obtain ⟨a', ha'⟩ := D.unimod.2 ψ
  have h0 : D.EF (a - n • a') = D.EF 0 := by
    rw [map_sub, map_nsmul, ha', hψ, sub_self, map_zero]
  exact ⟨a', sub_eq_zero.mp (D.unimod.1 h0)⟩
end GlobalTheory.TwistIsom
