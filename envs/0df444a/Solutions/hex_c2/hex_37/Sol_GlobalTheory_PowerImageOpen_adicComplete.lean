-- Prove2me | solution 1 for GlobalTheory.PowerImageOpen.adicComplete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:46:08.345917+00:00
-- url     : https://prove2.me/submissions/d6e0c5f5-3483-4055-b6c7-94a7341b59a1

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_a2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralOfBounded
import Theorems.hex_00.hex_cc.Thm_GlobalTheory_PowerImageOpen_mem_powImage_iff
import Theorems.hex_de.hex_5b.Thm_GlobalTheory_PowerImageOpen_isClosed_powImage
import Theorems.hex_ca.hex_b8.Thm_GlobalTheory_PowerImageOpen_not_isUnit_l
import Theorems.hex_fe.hex_09.Thm_GlobalTheory_PowerImageOpen_eq_zero_of_forall_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Topology Filter
open GlobalTheory GlobalTheory.PowerImageOpen
variable {l : ℕ} [Fact l.Prime] {LL : Type} [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
  {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.PowerImageOpen
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsModuleTopology ℚ_[l] LL]
    [IsTopologicalRing LL] (hinj : Function.Injective (algebraMap O LL))
    (ho : IsOpen (Set.range (algebraMap O LL))) (hc : IsCompact (Set.range (algebraMap O LL))) :
    IsAdicComplete (Ideal.span {(l : O)}) O := by
  have hsm : ∀ n : ℕ, (Ideal.span {(l : O)} ^ n • ⊤ : Submodule O O) = Ideal.span {(l : O) ^ n} := fun n => by
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  have hl : ¬ IsUnit (l : O) := not_isUnit_l hinj ho
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    refine eq_zero_of_forall_mem hl x fun n => ?_
    have h1 := hx n
    rw [hsm, SModEq.sub_mem, sub_zero] at h1
    exact h1
  · intro f hf
    obtain ⟨a, ⟨L, rfl⟩, hcl⟩ := hc.exists_clusterPt (f := Filter.map (fun k => algebraMap O LL (f k)) atTop)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun k => ⟨f k, rfl⟩)))
    refine ⟨L, fun n => ?_⟩
    rw [hsm, SModEq.sub_mem]
    have hC : IsClosed {y : LL | y - algebraMap O LL (f n) ∈ powImage l LL O n} :=
      (isClosed_powImage ho n).preimage (continuous_id.sub continuous_const)
    have hev : {y : LL | y - algebraMap O LL (f n) ∈ powImage l LL O n} ∈
        Filter.map (fun k => algebraMap O LL (f k)) atTop := by
      rw [Filter.mem_map]
      filter_upwards [eventually_ge_atTop n] with k hk
      have h2 := hf hk
      rw [hsm, SModEq.sub_mem] at h2
      show algebraMap O LL (f k) - algebraMap O LL (f n) ∈ powImage l LL O n
      rw [← map_sub]
      have h3 : f k - f n ∈ Ideal.span {(l : O) ^ n} := by
        have h4 := (Ideal.neg_mem_iff (I := Ideal.span {(l : O) ^ n})).2 h2
        rwa [neg_sub] at h4
      exact (mem_powImage_iff hinj n _).2 h3
    have hL := hC.closure_subset (hcl.mem_closure_of_mem _ hev)
    have hL' : L - f n ∈ Ideal.span {(l : O) ^ n} := by
      apply (mem_powImage_iff hinj n _).1
      rw [map_sub]
      exact hL
    have h5 := (Ideal.neg_mem_iff (I := Ideal.span {(l : O) ^ n})).2 hL'
    rwa [neg_sub] at h5
end GlobalTheory.PowerImageOpen
