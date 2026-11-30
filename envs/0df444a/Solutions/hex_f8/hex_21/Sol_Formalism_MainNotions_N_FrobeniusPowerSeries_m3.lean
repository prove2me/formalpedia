-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.m3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:42:34.606278+00:00
-- url     : https://prove2.me/submissions/2871a179-dc4d-4594-85f8-0e014c0a06d0

import Definitions.hex_06.hex_63.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_QuotientDistinguishedTorsionFree
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Filtration
import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Theorems.hex_97.hex_05.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_mem_iff_le
import Theorems.hex_b5.hex_e1.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_residue_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {g f : O⟦X⟧} (hg : IsDist g) (hf : IsDist f) (hlt : wdeg f < wdeg g) :
    cont ϖ g f = 0 := by
  by_contra hne
  have h1 : ((1 : ℕ) : ℕ∞) ≤ cont ϖ g f := by
    rw [Nat.cast_one]
    exact ENat.one_le_iff_ne_zero.2 hne
  have h2 := (Cont.mem_iff_le ϖ g f 1).2 h1
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 h2
  have hmap : f.map (IsLocalRing.residue O) =
      v.map (IsLocalRing.residue O) * g.map (IsLocalRing.residue O) := by
    rw [← huv, map_add, map_mul, map_mul, pow_one, PowerSeries.map_C, Cont.residue_unif hϖ, map_zero,
      mul_zero, zero_add]
  have hord : (g.map (IsLocalRing.residue O)).order ≤ (f.map (IsLocalRing.residue O)).order := by
    rw [hmap, PowerSeries.order_mul]
    exact le_add_self
  have hf0 : (f.map (IsLocalRing.residue O)).order ≠ ⊤ := fun h => hf (PowerSeries.order_eq_top.1 h)
  have h3 := ENat.toNat_le_toNat hord hf0
  unfold wdeg at hlt
  omega
end Formalism.MainNotions.N.FrobeniusPowerSeries
