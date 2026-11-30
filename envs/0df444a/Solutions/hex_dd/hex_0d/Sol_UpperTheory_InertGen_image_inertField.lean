-- Prove2me | solution 1 for UpperTheory.InertGen.image_inertField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:28:10.305713+00:00
-- url     : https://prove2.me/submissions/2b3a1dec-4402-4a29-9468-f2beb17fdd0c

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_e6.hex_f6.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycBasic
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
import Theorems.hex_5e.hex_3e.Thm_UpperTheory_InertGen_mem_inertField_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_14.hex_68.Thm_Formalism_FrobeniusOrbits_Cond_z_spec
import Theorems.hex_53.hex_06.Thm_Formalism_HC_Der_cyc_isGalois
import Theorems.hex_30.hex_a1.Thm_Formalism_HC_Der_emb_art
import Theorems.hex_75.hex_0b.Thm_Formalism_HC_Der_tauN_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
noncomputable section
open UpperTheory UpperTheory.InertGen
open Formalism.HC Formalism.FrobeniusOrbits Formalism.BasicNotions
variable {φ : Frame} (H : HostRaw φ)
namespace UpperTheory.InertGen
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω] (J : H.E →+* Ω) {l : ℕ} :
    ∃ z : Ω, z ^ ordCompl[l] H.condN = 1 ∧ ∀ x ∈ inertField H l, J x ∈ Subfield.closure {z} := by
  have hg := Der.cyc_isGalois H.condN
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Cond.Cyc H.condN →+* Ω, ∀ x, Ψ (Der.emb H x) = J x := by
    let _ : Algebra H.E (Cond.Cyc H.condN) := (Der.emb H).toRingHom.toAlgebra
    let _ : Algebra H.E Ω := J.toAlgebra
    have : IsScalarTower ℚ H.E (Cond.Cyc H.condN) :=
      IsScalarTower.of_algebraMap_eq fun x => ((Der.emb H).commutes x).symm
    have : Algebra.IsAlgebraic H.E (Cond.Cyc H.condN) := Algebra.IsAlgebraic.tower_top (K := ℚ) H.E
    let f : Cond.Cyc H.condN →ₐ[H.E] Ω := IsAlgClosed.lift
    exact ⟨f, fun x => f.commutes x⟩
  have hN : H.condN ≠ 0 := H.condN_ne_zero
  set w : Cond.Cyc H.condN := Cond.z H.condN ^ ordProj[l] H.condN with hw
  have hwp : IsPrimitiveRoot w (ordCompl[l] H.condN) :=
    (Cond.z_spec H.condN).pow (Nat.pos_of_ne_zero hN) (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  have hwN : w ^ H.condN = 1 := (hwp.pow_eq_one_iff_dvd _).2 (Nat.ordCompl_dvd _ _)
  refine ⟨Ψ w, by rw [← map_pow, hwp.pow_eq_one, map_one], fun x hx => ?_⟩
  have h1 : Der.emb H x ∈ ℚ⟮w⟯ := by
    rw [← IsGalois.fixedField_fixingSubgroup ℚ⟮w⟯, IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨u, rfl⟩ := (Der.tauN H.condN).surjective τ
    have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ w (mem_adjoin_simple_self _ _)
    rw [Der.tauN_root _ _ _ hwN] at h2
    have h3 : (u : ZMod H.condN).val ≡ 1 [MOD ordCompl[l] H.condN] := by
      have hw0 : w ≠ 0 := hwp.ne_zero (Nat.ordCompl_pos l hN).ne'
      rw [Nat.modEq_iff_dvd, ← hwp.zpow_eq_one_iff_dvd, zpow_sub₀ hw0, zpow_natCast, zpow_natCast, h2, pow_one,
        div_self hw0]
    rw [← Der.emb_art, (mem_inertField_iff H l x).1 hx u h3]
  have h4 : (ℚ⟮w⟯).toSubfield ≤ (Subfield.closure {Ψ w}).comap Ψ := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro y (⟨r, rfl⟩ | rfl)
    · show Ψ (algebraMap ℚ _ r) ∈ Subfield.closure {Ψ w}
      have : CharZero Ω := (RingHom.charZero_iff J.injective).1 inferInstance
      rw [eq_ratCast, map_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    · exact Subfield.subset_closure rfl
  rw [← hΨ]
  exact h4 h1
end UpperTheory.InertGen
