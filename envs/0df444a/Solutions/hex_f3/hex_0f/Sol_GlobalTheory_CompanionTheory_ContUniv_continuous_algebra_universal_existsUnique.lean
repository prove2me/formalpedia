-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ContUniv.continuous_algebra_universal_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:05.775609+00:00
-- url     : https://prove2.me/submissions/a8d174d1-51a2-424a-81b6-25d71d4698ab

import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_31.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsContinuousEpsilonPowerStatement
import Definitions.hex_d4.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpEpsilonRootIdempotentSumStatement
import Definitions.hex_e6.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRootStatement
import Definitions.hex_5d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsCoarsenToLowerLevelStatement
import Definitions.hex_83.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraUniversalProperty
import Theorems.hex_3d.hex_e2.Thm_GlobalTheory_CompanionTheory_ContUniv_map_existsUnique
import Theorems.hex_c2.hex_91.Thm_GlobalTheory_CompanionTheory_ContUniv_level
import Theorems.hex_cd.hex_5f.Thm_GlobalTheory_CompanionTheory_ContUniv_formula
import Theorems.hex_eb.hex_1b.Thm_GlobalTheory_CompanionTheory_ContUniv_rel_of_formula
import Theorems.hex_b6.hex_71.Thm_CrystallineSemistableComparison_RL_tilt_inj
import Theorems.hex_df.hex_6f.Thm_GlobalTheory_CompanionTheory_ContUniv_coi_map
import Theorems.hex_90.hex_0a.Thm_GlobalTheory_CompanionTheory_ContUniv_eq_sum_of_mul_sub
import Theorems.hex_16.hex_86.Thm_GlobalTheory_CompanionTheory_ContUniv_exists_roots
import Theorems.hex_5c.hex_91.Thm_GlobalTheory_CompanionTheory_ContUniv_roots_unique
import Theorems.hex_3d.hex_0f.Thm_GlobalTheory_CompanionTheory_ContUniv_sum_sharp_eq_one
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_14.hex_8d.Thm_GlobalTheory_CompanionTheory_Untilt_tilt_inj
import Theorems.hex_e1.hex_62.Thm_GlobalTheory_T_idempotents_coarsen_to_lower_level
import Theorems.hex_7d.hex_79.Thm_GlobalTheory_T_idempotents_unique_for_epsilon_root
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.ContUniv
theorem _root_.solution (ε : Eps l) {ρ : ℕ → ((base l).cont ℤ_[l]).A} (hρ : ∀ m, ρ (m + 1) ^ l = ρ m)
    (hF : ∀ m, ((base l).cont ℤ_[l]).sharp (ρ m) =
      ∑ c : ZMod (l ^ m), ((base l).cont ℤ_[l]).sharp (ind (base l) m c) *
        ((base l).cont ℤ_[l]).sharp (((base l).cont ℤ_[l]).s (ε.e m)) ^ c.val)
    (A t : PAlg l) (ht : t.IsTest) (φ : A ⟶ t) (u : (t.A)ˣ) (hu : t.sharp u = 1) :
    ∃! ψ : A.cont ℤ_[l] ⟶ t, A.toCont ℤ_[l] ≫ ψ = φ ∧
      Hom.f ψ (Hom.f (contMap A.fromBase ℤ_[l]) (ρ 0)) = u := by
  obtain ⟨r, hr0, hr⟩ := exists_roots t (u : t.A)
  have hr1 : t.sharp (r 0) = 1 := by rw [hr0, hu]
  choose e he hrel using level ε t ht r hr hr1
  have hcomp : ∀ (m n : ℕ) (h : m ≤ n) (c : ZMod (l ^ m)),
      e m c = ∑ c' with ZMod.castHom (pow_dvd_pow l h) (ZMod (l ^ m)) c' = c, e n c' := fun m n h c => by
    obtain ⟨h1, h2⟩ := GlobalTheory.T.idempotents_coarsen_to_lower_level ε t r hr h (e n) (he n) (hrel n)
    exact congrFun (GlobalTheory.T.idempotents_unique_for_epsilon_root ε t m (t.sharp (r m)) (e m) _ (he m) h1 (hrel m) h2) c
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, hψ⟩ := map_existsUnique A t φ e he hcomp
  have hv : ∀ (ψ' : A.cont ℤ_[l] ⟶ t) (m : ℕ), Hom.f ψ' (Hom.f (contMap A.fromBase ℤ_[l]) (ρ (m + 1))) ^ l =
      Hom.f ψ' (Hom.f (contMap A.fromBase ℤ_[l]) (ρ m)) := fun ψ' m => by
    rw [← map_pow, ← map_pow, hρ]
  refine ⟨ψ, ⟨hψ1, ?_⟩, fun ψ' ⟨h1, h2⟩ => hψ ψ' ⟨h1, fun m c => ?_⟩⟩
  · have hE : ∀ m, (fun c => Hom.f ψ (ind A m c)) = e m := fun m => funext (hψ2 m)
    have key : (fun m => Hom.f ψ (Hom.f (contMap A.fromBase ℤ_[l]) (ρ m))) = r := by
      refine RL.tilt_inj t _ _ (hv ψ) hr fun m => ?_
      rw [formula ε hF ψ m]
      have := eq_sum_of_mul_sub (a := fun c => t.sharp (e m c))
        (b := fun c : ZMod (l ^ m) => t.sharp (t.s (ε.e m)) ^ c.val) (sum_sharp_eq_one t (he m)) (hrel m)
      rw [this]
      exact Finset.sum_congr rfl fun c _ => by rw [hψ2 m c]
    exact (congrFun key 0).trans hr0
  · have key : (fun m => Hom.f ψ' (Hom.f (contMap A.fromBase ℤ_[l]) (ρ m))) = r :=
      roots_unique t (h2.trans hr0.symm) (hv ψ') hr
    refine congrFun (GlobalTheory.T.idempotents_unique_for_epsilon_root ε t m (t.sharp (r m)) _ (e m) (coi_map ψ' m) (he m) (fun c => ?_) (hrel m)) c
    have := rel_of_formula (coi_map ψ' m) (formula ε hF ψ' m) c
    rwa [show Hom.f ψ' (Hom.f (contMap A.fromBase ℤ_[l]) (ρ m)) = r m from congrFun key m] at this
end GlobalTheory.CompanionTheory.ContUniv
