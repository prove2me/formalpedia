-- Prove2me | solution 1 for GlobalTheory.LatticeStabLocal.IsComb.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:47.338563+00:00
-- url     : https://prove2.me/submissions/5fbd2fab-1aaa-43f4-a6f8-9ce6d0ec7f02

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Theorems.hex_a6.hex_95.Thm_GlobalTheory_LatticeStabLocal_isComb_zero
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_f3.hex_37.Thm_GlobalTheory_LatticeStabLocal_IsComb_neg
import Theorems.hex_5e.hex_39.Thm_GlobalTheory_LatticeStabLocal_isComb_tmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeStabLocal
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  {R : Type} [CommRing R] [Algebra F R] (T : Subring R) (N : Submodule (𝓞 E) (n → E))
  {k : ℕ} (s : Fin k → N)
variable {T N s}
namespace GlobalTheory.LatticeStabLocal
namespace IsComb
theorem _root_.solution (hs : Submodule.span ℤ (Set.range s) = ⊤) {t : E ⊗[F] R}
    (ht : t ∈ tensInt (F := F) R (intOE E) T) :
    ∀ {y : n → E ⊗[F] R}, IsComb T N s y → IsComb T N s (t • y) := by
  refine Subring.closure_induction
    (p := fun t _ => ∀ {y : n → E ⊗[F] R}, IsComb T N s y → IsComb T N s (t • y))
    ?_ ?_ ?_ ?_ ?_ ?_ ht
  · rintro x (⟨⟨e, ⟨e', rfl⟩⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩) y ⟨a, ha, ea⟩
    · have : ((algebraMap (𝓞 E) E e' ⊗ₜ[F] (1 : R)) • y : n → E ⊗[F] R) =
          ∑ j, fun i => (e' • (s j : n → E)) i ⊗ₜ[F] a j := by
        funext i
        rw [Pi.smul_apply, ea, smul_eq_mul, Finset.mul_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Pi.smul_apply, Algebra.smul_def]
      change IsComb T N s ((algebraMap (𝓞 E) E e' ⊗ₜ[F] (1 : R)) • y)
      rw [this]
      exact Finset.sum_induction _ (IsComb T N s) (fun _ _ hx hy => hx.add hy) isComb_zero
        fun j _ => isComb_tmul hs (N.smul_mem e' (s j).2) (ha j)
    · refine ⟨fun j => b * a j, fun j => mul_mem hb (ha j), fun i => ?_⟩
      change ((1 : E) ⊗ₜ[F] b) * y i = _
      rw [ea, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · intro y _; rw [zero_smul]; exact isComb_zero
  · intro y hy; rwa [one_smul]
  · intro a b _ _ ha hb y hy; rw [add_smul]; exact (ha hy).add (hb hy)
  · intro a _ ha y hy; rw [neg_smul]; exact (ha hy).neg
  · intro a b _ _ ha hb y hy; rw [mul_smul]; exact ha (hb hy)
end IsComb
end GlobalTheory.LatticeStabLocal
