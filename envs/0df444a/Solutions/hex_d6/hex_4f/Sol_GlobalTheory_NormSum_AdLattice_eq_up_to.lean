-- Prove2me | solution 1 for GlobalTheory.NormSum.AdLattice.eq_up_to
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:06:13.190018+00:00
-- url     : https://prove2.me/submissions/0c3f19b8-26bf-4f8b-8ebf-e37118e4b858

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Theorems.hex_84.hex_4c.Thm_GlobalTheory_NormSum_AdLattice_inv_entry
import Theorems.hex_43.hex_21.Thm_GlobalTheory_NormSum_AdLattice_smul_mem_lat
import Theorems.hex_2d.hex_d5.Thm_Formalism_UG_P_csDual_sig_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.AdLattice
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.NormSum.AdLattice
theorem _root_.solution (σ : E →ₐ[F] E) (g : GL n 𝒜)
    (hg : g ∈ UPts σ (1 : Matrix n n E) (FiniteAdeleRing (𝓞 F) F)) (p : ℕ)
    (h : ∀ i j, ∃ m : ℕ, Nat.Coprime m p ∧
      (m : 𝒜) * ((g : Matrix n n 𝒜) i j - (1 : Matrix n n 𝒜) i j) ∈ 𝒮) :
    ∃ s : ℕ, Nat.Coprime s p ∧ (∀ x ∈ lat (1 : GL n 𝒜), (s : E) • x ∈ lat g) ∧
      ∀ x ∈ lat g, (s : E) • x ∈ lat (1 : GL n 𝒜) := by
  choose m hm hmS using h
  set s : ℕ := ∏ q : n × n, m q.1 q.2 with hs
  have hint : ∀ i j, (s : 𝒜) * (g : Matrix n n 𝒜) i j ∈ 𝒮 := by
    intro i j
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : n × n => m q.1 q.2) (Finset.mem_univ (i, j))
    have h1 : (1 : Matrix n n 𝒜) i j ∈ 𝒮 := by
      rw [Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    have : (s : 𝒜) * (g : Matrix n n 𝒜) i j = (k : 𝒜) * ((m i j : 𝒜) *
        ((g : Matrix n n 𝒜) i j - (1 : Matrix n n 𝒜) i j)) + (s : 𝒜) * (1 : Matrix n n 𝒜) i j := by
      rw [hs, hk]; push_cast; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem _ k) (hmS i j)) (mul_mem (natCast_mem _ s) h1)
  refine ⟨s, Nat.Coprime.prod_left fun q _ => hm q.1 q.2, fun x hx => smul_mem_lat s ?_ hx,
    fun x hx => smul_mem_lat s ?_ hx⟩
  · intro i j
    rw [mul_one, inv_entry σ g hg]
    have := csDual_sig_mem σ (hint j i)
    rwa [map_mul, map_natCast] at this
  · intro i j
    rw [inv_one, one_mul]
    exact hint i j
end GlobalTheory.NormSum.AdLattice
