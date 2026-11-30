-- Prove2me | solution 1 for GlobalTheory.StageFirst.firstHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:31.653162+00:00
-- url     : https://prove2.me/submissions/54968100-c6cd-4b1c-b7a3-fd17e790dd42

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_64.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstHalfLocalCohomologyVanishingOfLocalDualityT
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOneOfMemProKer
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaVanishingNoInvariantsFirstHalfPlaces
import Theorems.hex_aa.hex_f8.Thm_GlobalTheory_StageFirst_isLocalHom_of_kills
import Theorems.hex_d5.hex_dc.Thm_GlobalTheory_StageFirst_frob_scalar
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_e6.hex_b5.Thm_GlobalTheory_AntiRamConj_mem_moveVal
import Theorems.hex_17.hex_ef.Thm_GlobalTheory_PrimeToInertia_l_mem
import Theorems.hex_ce.hex_d8.Thm_GlobalTheory_ResSel_isDual_dualRep
import Theorems.hex_24.hex_b1.Thm_GlobalTheory_ScalarFrob_dual_of_scalar
import Theorems.hex_72.hex_2c.Thm_GlobalTheory_ScalarFrob_eps_frob
import Theorems.hex_4b.hex_3e.Thm_GlobalTheory_ScalarFrob_eq_zero_of_scalar
import Theorems.hex_f4.hex_62.Thm_GlobalTheory_ScalarFrob_frob_scalar
import Theorems.hex_a8.hex_3c.Thm_GlobalTheory_ScalarFrob_natCast_eq_one
import Theorems.hex_01.hex_16.Thm_GlobalTheory_ScalarFrob_resT_apply
import Theorems.hex_a8.hex_01.Thm_GlobalTheory_T_twisted_representation_kills_small_subgroup
import Theorems.hex_e9.hex_f2.Thm_GlobalTheory_TameRead_exists_gen_read
import Theorems.hex_9b.hex_2b.Thm_GlobalTheory_TwistDet_antiHom_cConj
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_TwistDet_isFrob_smul
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_TwistDet_isPlaceOver_moveVal_cc
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.StageFirst
open IsLocalRing GlobalTheory.ScalarFrob GlobalTheory.PrimeToInertia GlobalTheory.AntiRamConj
open scoped Pointwise
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (i : X.Tw) (s : X.Sig i)
namespace GlobalTheory.StageFirst
theorem _root_.solution : TameLocal → ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → 0 < nu X i → ∀ (M R n : ℕ) (d : PlE D.host → (GE N →* Multiplicative (ZMod (X.l i ^ M)))) (A₀ : Finset (PlE D.host)) (L : Subgroup (GE N)) (z : GE N) (P : Fin R ⊕ Fin n → PlE D.host), nu X i + 1 ≤ M → IsTameInertiaElementAtTwistPrime X i z → Small2 i s M L z → PiLocalization₂ i M d A₀ L z P → ∀ (A : Type) [CommRing A] [IsLocalRing A] [Finite A] [Algebra (X.O0 i) A] (κ : GE N →* Aˣ) (ρ : GE N →* GL (Fin D.R.r) (X.O0 i)), Kills i A → (∀ g, ∃ k : ℕ, κ g ^ (X.l i ^ k) = 1) → (ρ = Tgl i s ∨ IsDual i s ρ) → ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [TopologicalSpace Y] [DiscreteTopology Y] (b : Fin R), (∀ v, Over (P (.inl b)) v → ∀ m, (∀ g ∈ DecV N v, repOn ρ κ Y g m = m) → m = 0) ∧ (AntiHom X.cc κ → (∀ τ ∈ Ine (F := D.host.E) (N.plOm.1 (P (.inl b))), κ τ = 1) → ∀ f : Z1 (repOn ρ κ Y), ∀ τ ∈ Ine (F := D.host.E) (N.plOm.1 (P (.inl b))), f.1 τ = 0 ∧ f.1 (cConj X τ) = 0) := by
  intro hT D N X bkP i s h hl2 M R n d A₀ L z P hM hz hL hP A _ _ _ _ κ ρ hK hκ hρ Y _ _ _ _ b
  have := isLocalHom_of_kills i hK
  have hA : ∀ v, Over (P (.inl b)) v → v ∉ X.S0 i ∧ (normV v : ResidueField (X.O0 i)) = 1 := fun v hv =>
    ⟨(hP.1.1 _ v hv).2.2.2.1, natCast_eq_one i (show 1 ≤ M by omega) (hP.1.1 _ v hv).2.2.2.2.2⟩
  have fix0 : ∀ v, Over (P (.inl b)) v → ∀ σ : GE N, IsFrob (N.plOm.1 v) (normV v) σ →
      ∀ m, repOn ρ κ Y σ m = m → m = 0 := by
    intro v hv σ hσ m hm
    obtain ⟨c, c0, c1, hc⟩ := frob_scalar i s bkP h hz hL.1 hA (hP.2.1 b).2 hv hσ
    obtain ⟨c', c1', hc'⟩ : ∃ c' : ResidueField (X.O0 i), c' ≠ 1 ∧
        ((ρ σ : GL (Fin D.R.r) (X.O0 i)) : Matrix (Fin D.R.r) (Fin D.R.r) (X.O0 i)).map (residue _) = c' • 1 := by
      rcases hρ with rfl | hρ
      · exact ⟨c, c1, by rw [Tgl_coe, ← resT_apply, hc]⟩
      · exact ⟨c⁻¹, inv_ne_one.2 c1, by rw [hρ, dual_of_scalar i s (eps_frob i (hA v hv).1 (hA v hv).2 hσ) c0 hc]⟩
    exact eq_zero_of_scalar Fact.out (l_mem i) ρ κ (hκ σ) c1' hc' (q := 1) Nat.cast_one m (by rw [one_smul]; exact hm)
  have fix : ∀ v, Over (P (.inl b)) v → ∀ B : ValuationSubring N.Om, IsPlaceOver B v → ∀ σ : GE N, IsFrob B (normV v) σ →
      ∀ m, repOn ρ κ Y σ m = m → m = 0 := by
    intro v hv B hB σ hσ m hm
    obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (F := D.host.E) hB (N.plOm.2 v)
    have h3 := isFrob_smul hσ g
    rw [hg] at h3
    have h4 := fix0 v hv _ h3 (repOn ρ κ Y g m) (by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, hm])
    have h5 := congrArg (repOn ρ κ Y g⁻¹) h4
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at h5
  have van : ∀ v, Over (P (.inl b)) v → ∀ B : ValuationSubring N.Om, IsPlaceOver B v →
      (∀ τ ∈ Ine (F := D.host.E) B, κ τ = 1) → ∀ f : Z1 (repOn ρ κ Y), ∀ τ ∈ Ine (F := D.host.E) B, f.1 τ = 0 := by
    intro v hv B hB hκB f
    obtain ⟨γ, -, hγ⟩ := GlobalTheory.TameRead.exists_gen_read hT.1 D.host.E N.Om (X.l i) B v hB
      (fun h => (hA v hv).1 (X.twistExcludedPlaces_contains_residueChar i h))
    have h1 : ∀ m : Fin D.R.r → Y, (X.l i ^ (nu X i + 1)) • m = 0 := fun m => by
      have := hK ((X.l i : X.O0 i) ^ nu X i * (X.l i : X.O0 i))
        (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (l_mem i))
      rw [map_mul, map_pow, map_natCast] at this
      rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow, pow_succ, this, zero_smul]
    have h2 : normV v ≡ 1 [MOD X.l i ^ (nu X i + 1)] := by
      have hq := (hP.1.1 _ v hv).2.2.2.2.2
      have hd : X.l i ^ (nu X i + 1) ∣ 2 * X.l i ^ M := Dvd.dvd.mul_left (pow_dvd_pow _ hM) 2
      have h6 : normV v ≡ 1 [MOD 2 * X.l i ^ M] := by
        rw [← hq]
        exact (Nat.mod_modEq _ _).symm
      exact h6.of_dvd hd
    have h3 : ∀ σ ∈ Ine (F := D.host.E) B, ∀ m, repOn ρ κ Y σ m = m := by
      intro σ hσ m
      have hσL := (hP.2.1 b).1 v hv B hB hσ
      rcases hρ with rfl | hρ
      · rw [(GlobalTheory.T.twisted_representation_kills_small_subgroup D N X i s hl2 M L z hM hL A κ _ hK (isDual_dualRep i s) Y σ hσL).1, hκB σ hσ, Units.val_one,
          one_smul]
      · rw [(GlobalTheory.T.twisted_representation_kills_small_subgroup D N X i s hl2 M L z hM hL A κ _ hK hρ Y σ hσL).2.1, hκB σ hσ, Units.val_one, one_smul]
    obtain ⟨h4, h5⟩ := hγ A _ (repOn ρ κ Y) (nu X i + 1) h1 h2 h3 f
    obtain ⟨φ, hφ⟩ := exists_isFrob (F := D.host.E) hB
    exact h4 (fix v hv B hB φ hφ _ (h5 φ hφ))
  refine ⟨fun v hv m hm => ?_, fun hanti hκI f τ hτ => ⟨van _ (over_refl _) _ (N.plOm.2 _) hκI f τ hτ, ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := exists_isFrob (N.plOm.2 v)
    exact fix0 v hv σ hσ m (hm σ hσ.1)
  · obtain ⟨v, hv⟩ := exists_isConjPl (P (.inl b))
    refine van v (Or.inr hv) _ (isPlaceOver_moveVal_cc X hv (N.plOm.2 _)) (fun σ hσ => ?_) f _ (cConj_mem_ine X hτ)
    have h1 := cConj_mem_ine X hσ
    have e : moveVal X.cc (moveVal X.cc (N.plOm.1 (P (.inl b)))) = N.plOm.1 (P (.inl b)) := by
      ext y
      rw [mem_moveVal, mem_moveVal, cc_symm, cc_symm, cc_cc]
    rw [e] at h1
    have h2 := hκI _ h1
    rwa [antiHom_cConj X hanti, inv_eq_one] at h2
end GlobalTheory.StageFirst
