-- Prove2me | solution 1 for Formalism.L2.Col.rf_cs_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:15:02.409765+00:00
-- url     : https://prove2.me/submissions/eabbb561-1301-45c4-8ce6-02229d7e66ab

import Mathlib
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_Columns_RowFormsSum
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_5a.hex_7b.Thm_Formalism_HermitianLattices_RamifiedLatticeOperators_fubini_over_orbits
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {Γ D M : Type} [Group Γ] [MulAction Γ D] [AddCommGroup M] [Module ℚ M]
namespace Formalism.L2.Col
theorem _root_.solution (N : Subgroup Γ) [Finite (Γ ⧸ N)] (F : D → M) (hF : ∀ (γ : Γ) (d : D), F (γ • d) = F d)
    (hfin : ∀ d : D, Finite (MulAction.stabilizer Γ d)) (RΓ RN : Finset D)
    (hΓ : ∀ d : D, ∃! r, r ∈ RΓ ∧ r ∈ MulAction.orbit Γ d)
    (hN : ∀ d : D, ∃! r, r ∈ RN ∧ r ∈ MulAction.orbit N d) :
    ∑ r ∈ RN, ((Nat.card (MulAction.stabilizer N r) : ℚ))⁻¹ • F r =
      (Nat.card (Γ ⧸ N) : ℚ) • ∑ r ∈ RΓ, ((Nat.card (MulAction.stabilizer Γ r) : ℚ))⁻¹ • F r := by
  classical
  have := Fintype.ofFinite (Γ ⧸ N)
  have hinj : Function.Injective fun r : D => ((r, ((1 : Γ) : Γ ⧸ N)) : D × Γ ⧸ N) := fun a b h => congrArg Prod.fst h
  have key := Formalism.HermitianLattices.RamifiedLatticeOperators.fubini_over_orbits Γ (D × Γ ⧸ N) D M Prod.fst
    (fun y => Finset.univ.image fun a : Γ ⧸ N => (y, a)) (fun p => F p.1)
    (RN.image fun r : D => ((r, ((1 : Γ) : Γ ⧸ N)) : D × Γ ⧸ N)) RΓ (fun _ _ => rfl)
    (by
      intro p y
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, -, rfl⟩
        rfl
      · rintro rfl
        exact ⟨p.2, Finset.mem_univ _, rfl⟩)
    (fun γ p => hF γ p.1) hfin
    (by
      rintro ⟨d, a⟩
      induction a using QuotientGroup.induction_on with
      | H g =>
      obtain ⟨r0, ⟨hr0, n, hn⟩, huniq⟩ := hN (g⁻¹ • d)
      have hn' : (n : Γ) • g⁻¹ • d = r0 := hn
      refine ⟨(r0, ((1 : Γ) : Γ ⧸ N)), ⟨Finset.mem_image_of_mem _ hr0, (n : Γ) * g⁻¹, ?_⟩, ?_⟩
      · refine Prod.ext ?_ ?_
        · show ((n : Γ) * g⁻¹) • d = r0
          rw [mul_smul, hn']
        · show ((n : Γ) * g⁻¹) • ((g : Γ) : Γ ⧸ N) = ((1 : Γ) : Γ ⧸ N)
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, inv_mul_cancel_right, eq_comm, QuotientGroup.eq, inv_one, one_mul]
          exact n.2
      · rintro p ⟨hp, γ, hγ⟩
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
        have h1 : γ • d = r := congrArg Prod.fst hγ
        have h2 : γ • ((g : Γ) : Γ ⧸ N) = ((1 : Γ) : Γ ⧸ N) := congrArg Prod.snd hγ
        have h3 : γ * g ∈ N := by
          rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq, inv_one, one_mul] at h2
          exact h2
        have h4 : r = r0 := huniq r ⟨hr, ⟨γ * g, h3⟩, by
          show (γ * g) • g⁻¹ • d = r
          rw [smul_smul, mul_inv_cancel_right, h1]⟩
        rw [h4])
    hΓ
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at key
  rw [Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (key.trans (Finset.sum_congr rfl fun y _ => ?_))
  · rw [Nat.card_congr (rf_stabEquiv N r)]
  · rw [Finset.sum_image (fun a _ b _ h => congrArg Prod.snd h)]
    show _ • ∑ _a : Γ ⧸ N, F y = _
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul, smul_comm]
end Formalism.L2.Col
