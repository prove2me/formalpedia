-- Prove2me | solution 1 for GlobalTheory.Mem.DuInt.mass_mul_idx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:41:36.273867+00:00
-- url     : https://prove2.me/submissions/0a402820-dab7-45b2-9102-84548bd6650c

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
import Theorems.hex_b8.hex_81.Thm_GlobalTheory_Mem_DuInt_idx_eq
import Theorems.hex_fc.hex_8c.Thm_GlobalTheory_Mem_DuInt_card_dvd_card_GL
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_90.hex_84.Thm_Formalism_HermitianLatticesTheory_autFinite
import Theorems.hex_b8.hex_8d.Thm_Formalism_HermitianLatticesTheory_final_massBasic
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4a.hex_58.Thm_Formalism_L2_Col_DecoSet_prime_le_of_dvd_card
import Theorems.hex_64.hex_69.Thm_Formalism_L2_Col_prime_le_of_dvd_card
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.MainNotions Formalism.L2.Col
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DuInt
variable {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
namespace GlobalTheory.Mem.DuInt
theorem _root_.solution [StarRing E] (h : V →ₗ⋆[E] V →ₗ[E] E) (hs : h.IsSymm)
    (hpos : ∀ x : V, x ≠ 0 → 0 < Algebra.trace ℚ E (h x x))
    (L : Submodule (𝓞 E) V) (hL : Submodule.IsLattice E L) (w : Ideal (𝓞 E)) [hw : w.IsMaximal]
    {g : ℕ} (hg : g.Prime) (hgw : (g : 𝓞 E) ∈ w) (hn : Ideal.absNorm w = g)
    (hbig : Module.finrank ℚ E * Module.finrank E V + 1 < g) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) = Formalism.HermitianLatticesTheory.mass h L * StandardLattice.idxColLoc g (Module.finrank E V) := by
  obtain ⟨⟨s, hs₀⟩, hm, hp⟩ := Formalism.HermitianLatticesTheory.final_massBasic E V h hs hpos L hL
  obtain ⟨m, hm0, hm1, hm2⟩ := idx_eq g (Module.finrank E V) hg
  have key : ∀ M ∈ s, ((m / Nat.card (Formalism.ThetaLiftIndependence.autL h M) : ℕ) : ℝ) = ((Nat.card (Formalism.ThetaLiftIndependence.autL h M) : ℕ) : ℝ)⁻¹ * m := by
    intro M hM
    have hMl := (hs₀.1 M hM).1
    have hfin := Formalism.HermitianLatticesTheory.autFinite E V h hs hpos M hMl
    have : Finite (Formalism.HermitianLatticesTheory.isom h ⊓ autLat M : Subgroup (V ≃ₗ[E] V)) := hfin.to_subtype
    have e : Nat.card (Formalism.ThetaLiftIndependence.autL h M) = Nat.card (Formalism.HermitianLatticesTheory.isom h ⊓ autLat M : Subgroup (V ≃ₗ[E] V)) := rfl
    have h1 := card_dvd_card_GL M hMl w hg hgw hn hbig (Formalism.HermitianLatticesTheory.isom h ⊓ autLat M) inf_le_right
    have h2 : (Nat.card (Formalism.HermitianLatticesTheory.isom h ⊓ autLat M : Subgroup (V ≃ₗ[E] V))).Coprime g := by
      rw [Nat.coprime_comm, hg.coprime_iff_not_dvd]
      intro hd
      have := prime_le_of_dvd_card _ hg hd
      omega
    rw [hm2] at h1
    have h3 := (h2.pow_right _).dvd_of_dvd_mul_left h1
    rw [e, Nat.cast_div h3 (by exact_mod_cast Nat.card_pos.ne'), div_eq_inv_mul]
  have e : ((∑ M ∈ s, m / Nat.card (Formalism.ThetaLiftIndependence.autL h M) : ℕ) : ℝ) =
      Formalism.HermitianLatticesTheory.mass h L * StandardLattice.idxColLoc g (Module.finrank E V) := by
    rw [hm s hs₀, ← hm1, Finset.sum_mul, Nat.cast_sum]
    exact Finset.sum_congr rfl key
  refine ⟨_, ?_, e⟩
  have : (0 : ℝ) < Formalism.HermitianLatticesTheory.mass h L * StandardLattice.idxColLoc g (Module.finrank E V) :=
    mul_pos hp (by rw [← hm1]; exact_mod_cast hm0)
  rw [← e] at this
  exact_mod_cast this
end GlobalTheory.Mem.DuInt
