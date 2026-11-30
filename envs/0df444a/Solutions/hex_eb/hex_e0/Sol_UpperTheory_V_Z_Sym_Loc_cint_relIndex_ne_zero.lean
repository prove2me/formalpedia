-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.cint_relIndex_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:29:52.250013+00:00
-- url     : https://prove2.me/submissions/bbc80ddd-fdab-4663-a78f-a7adbb9c5794

import Definitions.hex_1b.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_NormOneIsCoboundaryUnramifiedQuadratic
import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Theorems.hex_5b.hex_20.Thm_P2M_UpperTheory_V_Z_Sym_Loc_quo_mul__bc25038e6832
import Theorems.hex_91.hex_4b.Thm_P2M_UpperTheory_V_Z_Sym_Loc_quo_one__0115b12cf489
import Theorems.hex_9a.hex_00.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_of_trace_norm
import Theorems.hex_f4.hex_f9.Thm_UpperTheory_V_Z_Sym_Loc_int_denom
import Theorems.hex_80.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_finite_quot_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc
theorem _root_.solution (h : IsLoc O Δ) (hτ : τ ^ 2 - 4 ≠ 0) {m : O} (hm : m ≠ 0)
    (H : Subgroup (Etau K τ)ˣ)
    (hH : ∀ z ∈ Cint O τ, ∀ r : Etau K τ, IsIntegral O r → quo z = 1 + algebraMap O K m • r → z ∈ H) :
    H.relIndex (Cint O τ) ≠ 0 := by
  classical
  haveI := h.frac
  obtain ⟨c, hc, hcx⟩ := int_denom h hτ
  obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := O) τ
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hQq : algebraMap O K q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hQc : algebraMap O K c ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc)
  have eτ : τ * algebraMap O K q = algebraMap O K p := by
    rw [← hpq, div_mul_cancel₀ _ hQq]
  have hM0 : c * m * q ≠ 0 := mul_ne_zero (mul_ne_zero hc hm) hq0
  haveI : Finite (O ⧸ Ideal.span {c * m * q}) := finite_quot_span h hM0
  have hint : ∀ z : Cint O τ, IsIntegral O (quo z.1) ∧ IsIntegral O (quo z.1⁻¹) := fun z => z.2
  let A : Cint O τ → O := fun z => Classical.choose (hcx _ (hint z).1)
  let B : Cint O τ → O := fun z => Classical.choose (Classical.choose_spec (hcx _ (hint z).1))
  have hAB : ∀ z, algebraMap O K c * (quo z.1).re = algebraMap O K (A z) ∧
      algebraMap O K c * (quo z.1).im = algebraMap O K (B z) :=
    fun z => Classical.choose_spec (Classical.choose_spec (hcx _ (hint z).1))
  let f : Cint O τ → (O ⧸ Ideal.span {c * m * q}) × (O ⧸ Ideal.span {c * m * q}) :=
    fun z => (Ideal.Quotient.mk _ (A z), Ideal.Quotient.mk _ (B z))
  have key : ∀ z1 z2 : Cint O τ, f z1 = f z2 → z1⁻¹ * z2 ∈ H.subgroupOf (Cint O τ) := by
    intro z1 z2 hf
    simp only [f, Prod.mk.injEq] at hf
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hf.1.symm)
    obtain ⟨s', hs'⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp hf.2.symm)
    have hr : IsIntegral O (⟨algebraMap O K q * algebraMap O K s, algebraMap O K q * algebraMap O K s'⟩ :
        Etau K τ) := by
      apply isIntegral_of_trace_norm (2 * q * s + p * s') (q * q * s * s + p * q * s * s' + q * q * s' * s')
      · rw [QuadraticAlgebra.trace_def]
        simp only [map_add, map_mul, map_ofNat]
        linear_combination (algebraMap O K s') * eτ
      · rw [QuadraticAlgebra.norm_def]
        simp only [map_add, map_mul]
        linear_combination (algebraMap O K q * algebraMap O K s * algebraMap O K s') * eτ
    have hdiff : quo z2.1 = quo z1.1 + algebraMap O K m •
        (⟨algebraMap O K q * algebraMap O K s, algebraMap O K q * algebraMap O K s'⟩ : Etau K τ) := by
      obtain ⟨h1a, h1b⟩ := hAB z1
      obtain ⟨h2a, h2b⟩ := hAB z2
      have ea := congrArg (algebraMap O K) hs
      have eb := congrArg (algebraMap O K) hs'
      simp only [map_mul, map_sub] at ea eb
      ext
      · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, smul_eq_mul]
        apply mul_left_cancel₀ hQc
        linear_combination h2a - h1a - ea
      · simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, smul_eq_mul]
        apply mul_left_cancel₀ hQc
        linear_combination h2b - h1b - eb
    apply Subgroup.mem_subgroupOf.mpr
    apply hH _ (z1⁻¹ * z2).2 _ ((hint z1).2.mul hr)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, quo_mul', hdiff, mul_add, ← quo_mul', inv_mul_cancel,
      quo_one', mul_smul_comm]
  have hfin : Finite (Cint O τ ⧸ H.subgroupOf (Cint O τ)) := by
    let g : Set.range f → Cint O τ ⧸ H.subgroupOf (Cint O τ) :=
      fun s => QuotientGroup.mk (Classical.choose s.2)
    apply Finite.of_surjective g
    intro Q0
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective Q0
    refine ⟨⟨f z, z, rfl⟩, ?_⟩
    exact QuotientGroup.eq.mpr (key _ _ (Classical.choose_spec (⟨z, rfl⟩ : ∃ y, f y = f z)))
  show (H.subgroupOf (Cint O τ)).index ≠ 0
  exact Subgroup.index_ne_zero_of_finite
end UpperTheory.V.Z.Sym.Loc
