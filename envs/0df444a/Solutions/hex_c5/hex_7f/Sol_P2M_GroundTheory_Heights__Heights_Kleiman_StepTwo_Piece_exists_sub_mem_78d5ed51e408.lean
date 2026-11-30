-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_exists_sub_mem_78d5ed51e408
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:46:35.941928+00:00
-- url     : https://prove2.me/submissions/570bd684-ff80-4b11-afb6-d777e2bb1c64

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
  {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  (N₀ N₁ : FinGradedSub (S := S) (x := x) E) {g : E} {e : ℤ} (pp : Ideal (Poly S N)) (Q : SubSystem S x Ω)
  (c : ℤ)
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution
    (hN : ∀ c, N₁.piece c = N₀.piece c ⊔ Submodule.span S
      {z | ∃ (f : Poly S N) (d : ℕ), f.IsHomogeneous d ∧ e + d = c ∧ z = aeval x f • g})
    (I : Chart x) {y : E} (hy : y ∈ ((N₁.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) :
    y ∈ approx I ((Q.twist (twistSys S x (c - e))).sub I)
      (((N₀.tildeSys 0).twist (Q.twist (twistSys S x c))).sub I) g := by
  rw [twist_sub_def] at hy
  refine Submodule.span_le.mpr ?_ hy
  rintro _ ⟨w, hw, m, hm, rfl⟩
  change m ∈ N₁.tilde 0 I at hm
  unfold FinGradedSub.tilde at hm
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨n, s, a, d, hs, hsd, hn, had, rfl⟩ := hm
    have hs0 := eval_ne_zero_of_mem_monos I hs
    rw [hN a] at hn
    obtain ⟨n₀, hn₀, n₁, hn₁, rfl⟩ := Submodule.mem_sup.mp hn
    clear hn
    rw [smul_add, smul_add]
    refine add_mem ⟨0, zero_mem _, ?_⟩ ?_
    · rw [zero_smul, sub_zero]
      exact Submodule.subset_span ⟨w, hw, (aeval x s)⁻¹ • n₀,
        Submodule.subset_span ⟨n₀, s, a, d, hs, hsd, hn₀, had, rfl⟩, rfl⟩
    · induction hn₁ using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨f, d', hf, hd', rfl⟩ := hz
        have ho : aeval x f / aeval x s ∈ twistMod S x (-e) I :=
          Submodule.subset_span ⟨f, s, d, d', hs, hf, hsd, by omega, rfl⟩
        have h1 := mul_mem_twist_twistSys Q I hw ho
        rw [← sub_eq_add_neg] at h1
        refine ⟨w * (aeval x f / aeval x s), h1, ?_⟩
        have h2 : w • (aeval x s)⁻¹ • aeval x f • g - (w * (aeval x f / aeval x s)) • g = 0 := by
          rw [smul_smul, smul_smul, sub_eq_zero]
          congr 1
          field_simp
        rw [h2]
        exact zero_mem _
      | zero => rw [smul_zero, smul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [smul_add, smul_add]; exact add_mem ha hb
      | smul r z _ hz =>
        rw [smul_comm (aeval x s)⁻¹ r z, smul_comm w r]
        rw [← algebraMap_smul Ω r]
        exact Submodule.smul_mem _ (algebraMap S (chartRing S x I) r) hz
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul a m _ hm =>
    change w • ((a : Ω) • m) ∈ _
    rw [smul_comm]
    exact Submodule.smul_mem _ a hm
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
