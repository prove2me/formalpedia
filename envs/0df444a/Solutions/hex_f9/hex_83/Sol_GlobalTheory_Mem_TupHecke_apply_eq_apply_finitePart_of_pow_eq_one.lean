-- Prove2me | solution 1 for GlobalTheory.Mem.TupHecke.apply_eq_apply_finitePart_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:14.35632+00:00
-- url     : https://prove2.me/submissions/9743900f-e559-4655-b30e-d8add62c6f68

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TupHecke
variable {L : Type} [Field L] [NumberField L]
variable {G : Type} [CommGroup G]
namespace GlobalTheory.Mem.TupHecke
theorem _root_.solution [IsTotallyComplex L] (ψ : Ideles L →* G) {n : ℕ} (hn : 0 < n) (h : ∀ a, ψ a ^ n = 1)
    (a : Ideles L) : ψ a = ψ (incl L (finP L a)) := by
  have hroot : ∀ (w : InfinitePlace L) (z : w.Completion), ∃ y, y ^ n = z := fun w z => by
    let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (e z) hn
    exact ⟨e.symm y, by rw [← map_pow, hy, e.symm_apply_apply]⟩
  choose y hy using fun w => hroot w ((a : AdeleRing (𝓞 L) L).1 w)
  let Y : AdeleRing (𝓞 L) L := (y, 1)
  have e : Y ^ n = ((a * (incl L (finP L a))⁻¹ : Ideles L) : AdeleRing (𝓞 L) L) := by
    refine Prod.ext (funext fun w => (hy w).trans (mul_one _).symm) ?_
    exact (one_pow n).trans (congrArg Prod.snd a.mul_inv).symm
  have hu : IsUnit Y := (isUnit_pow_iff hn.ne').1 (e ▸ Units.isUnit _)
  obtain ⟨b, hb⟩ := hu
  have e2 : b ^ n = a * (incl L (finP L a))⁻¹ := Units.ext (by rw [Units.val_pow_eq_pow_val, hb, e])
  have := h b
  rwa [← map_pow, e2, map_mul, map_inv, mul_inv_eq_one] at this
end GlobalTheory.Mem.TupHecke
