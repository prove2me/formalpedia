-- Prove2me | solution 1 for GlobalTheory.KeyOriginBaseChangeCons.comap_maximalIdeal_eq_originIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:17:02.637822+00:00
-- url     : https://prove2.me/submissions/0cd526b0-e195-42d1-bf1d-8c632afc1499

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensorAlt
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRetract
import Theorems.hex_c7.hex_75.Thm_GlobalTheory_KeyOriginBaseChangeCons_mem_originIdeal_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBaseChangeCons
namespace GlobalTheory.KeyOriginBaseChangeCons
theorem _root_.solution {T O A₁ : Type} [CommRing T] [IsLocalRing T] [CommRing O]
    [IsLocalRing O] [Algebra T O] [Algebra (Polynomial T) O] [IsScalarTower T (Polynomial T) O]
    [IsLocalHom (algebraMap T O)] (hXO : algebraMap (Polynomial T) O X ∈ maximalIdeal O)
    [CommRing A₁] [IsLocalRing A₁] (i₁ : A₁ →+* T) [IsLocalHom i₁] :
    (maximalIdeal O).comap ((algebraMap (Polynomial T) O).comp (mapRingHom i₁)) =
      GlobalTheory.KeyOriginCut.originIdeal A₁ := by
  ext p
  rw [Ideal.mem_comap, mem_originIdeal_iff, RingHom.comp_apply, coe_mapRingHom]
  set q := p.map i₁
  have hsplit : algebraMap (Polynomial T) O q =
      algebraMap (Polynomial T) O (q - C (q.coeff 0)) + algebraMap T O (q.coeff 0) := by
    rw [map_sub, IsScalarTower.algebraMap_apply T (Polynomial T) O, algebraMap_eq]; ring
  have hX : algebraMap (Polynomial T) O (q - C (q.coeff 0)) ∈ maximalIdeal O := by
    obtain ⟨r, hr⟩ := (X_dvd_sub_C (p := q))
    rw [hr, map_mul]
    exact Ideal.mul_mem_right _ _ hXO
  rw [hsplit]
  constructor
  · intro h
    have h' : algebraMap T O (q.coeff 0) ∈ maximalIdeal O := by
      have := Ideal.sub_mem _ h hX
      simpa using this
    rw [mem_maximalIdeal, map_mem_nonunits_iff, ← mem_maximalIdeal, coeff_map,
      mem_maximalIdeal, map_mem_nonunits_iff, ← mem_maximalIdeal] at h'
    exact h'
  · intro h
    refine Ideal.add_mem _ hX ?_
    rw [mem_maximalIdeal, map_mem_nonunits_iff, ← mem_maximalIdeal, coeff_map,
      mem_maximalIdeal, map_mem_nonunits_iff, ← mem_maximalIdeal]
    exact h
end GlobalTheory.KeyOriginBaseChangeCons
