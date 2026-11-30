-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_secsOnZChart_mono_76392fac53e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:00:13.315358+00:00
-- url     : https://prove2.me/submissions/19956405-247c-435f-9a15-c46d939d8fd7

import Mathlib
import Definitions.hex_45.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmpleZFamilySt
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_0e.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmpleZFamily
import Theorems.hex_34.hex_20.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_smul_mem_twist_pow_5ff4c39bbc0c
import Theorems.hex_33.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_prod_pow_mem_3b44bad7dd98
import Theorems.hex_e5.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleZFamily_mem_secsOnZChart_911075d7a669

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
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {E : Type v} [AddCommGroup E] [Module Ω E] [Module S E] [IsScalarTower S Ω E]
  {r : ℕ} {h : Fin (r + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
theorem _root_.solution (F : SubSystem S x E) (H : SubSystem S x Ω) (I : Chart x)
    (hh : ∀ l, h l ∈ H.sub I) {J J' : Chart h} (hJ : J.1 ⊆ J'.1) {e : E}
    (he : e ∈ secsOnZChart F H h I J) : e ∈ secsOnZChart F H h I J' := by
  classical
  rw [mem_secsOnZChart F H I hh] at he ⊢
  obtain ⟨n, hn⟩ := he
  refine ⟨n, ?_⟩
  have e1 : xProd J' ^ n • e = (∏ l ∈ J'.1 \ J.1, h l) ^ n • (xProd J ^ n • e) := by
    rw [smul_smul, ← mul_pow]
    unfold xProd
    rw [Finset.prod_sdiff hJ]
  rw [e1]
  have := smul_mem_twist_pow F H I hn (prod_pow_mem H I hh (J'.1 \ J.1) n)
  rwa [← Nat.add_mul, Nat.add_comm, Finset.card_sdiff_add_card_eq_card hJ] at this
end GroundTheory.Heights₂.Heights.Kleiman.VeryAmpleZFamily
