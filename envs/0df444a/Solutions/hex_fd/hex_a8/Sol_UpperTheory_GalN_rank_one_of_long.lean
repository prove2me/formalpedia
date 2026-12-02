-- Prove2me | solution 1 for UpperTheory.GalN.rank_one_of_long
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:37.493461+00:00
-- url     : https://prove2.me/submissions/c164c311-f8d5-4d70-9649-6ff5ad2505e6

import Definitions.hex_9d.hex_ae.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_AllCuspidalOpenBound
import Definitions.hex_24.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SegmentEigenvalueSumFormula
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_86.hex_8b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RankOneOfLong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open GlobalTheory
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.MainNotions.N Formalism.MainNotions.SumRepresentations Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
namespace UpperTheory.GalN
theorem _root_.solution {Pa : List (Part A.CG)} (hr : rankIso N A Pa = R.nV) {p : Part A.CG} (hp : p ∈ Pa)
    (ha : 1 ≤ p.a) (ht : R.t ≤ p.d) : p.a = 1 := by
  have h1 : p.a * p.d ≤ rankIso N A Pa :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun p : Part A.CG => p.a * p.d) hp)
  have h2 : R.r + 5 ≤ R.t := R.rank_add_five_le
  rw [hr, Ranks.nV] at h1
  by_contra hne
  have h3 : 2 * R.t ≤ p.a * p.d := Nat.mul_le_mul (by omega) ht
  omega
end UpperTheory.GalN
