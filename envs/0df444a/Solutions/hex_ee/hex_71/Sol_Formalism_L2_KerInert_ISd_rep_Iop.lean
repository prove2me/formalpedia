-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.rep_Iop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:00:31.363725+00:00
-- url     : https://prove2.me/submissions/10a8c2a3-2f50-4abb-b485-28cf940d2d16

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_3e.hex_b6.Thm_Formalism_L2_KerInert_ISd_good_al
import Theorems.hex_1a.hex_57.Thm_Formalism_L2_KerInert_ISd_good_iota
import Theorems.hex_a1.hex_ff.Thm_Formalism_L2_KerInert_ISd_good_mul
import Theorems.hex_c9.hex_44.Thm_Formalism_L2_KerInert_ISd_rep_U
import Theorems.hex_ce.hex_08.Thm_Formalism_L2_KerInert_ISd_rep_smul
import Theorems.hex_06.hex_78.Thm_Formalism_L2_KerInert_ISd_rep_sum
import Theorems.hex_33.hex_49.Thm_Formalism_L2_KerInert_ISd_rep_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {D : D7} {N N' : ℕ} (T : Tor D)
variable {lam T}
theorem solution {Pt Pt' : VC D N N' → Prop} {F G : VC D N N' → ℂ} {La₁ La₂ : AddSubgroup (VC D N N')}
    (h : Rep lam T Pt F G)
    (hx : ∀ x ∈ La₂, ∀ y, Pt y → Good lam (IO.cf T x y) ∧ Pt' (x + y))
    (hidx : (La₁.addSubgroupOf La₂).index ≠ 0 → Nat.Coprime (La₁.addSubgroupOf La₂).index p) :
    Rep lam T Pt' (Iop D T La₁ La₂ F) G := by
  classical
  by_cases h0 : (La₁.addSubgroupOf La₂).index = 0
  · have e : Iop D T La₁ La₂ F = fun _ => 0 := by
      funext z
      simp [Iop, h0]
    rw [e]
    exact rep_zero
  · haveI : (La₁.addSubgroupOf La₂).FiniteIndex := ⟨h0⟩
    haveI : Fintype (La₂ ⧸ La₁.addSubgroupOf La₂) := Fintype.ofFinite _
    have e : Iop D T La₁ La₂ F = fun z => ∑ q : La₂ ⧸ La₁.addSubgroupOf La₂,
        ((Real.sqrt ((La₁.addSubgroupOf La₂).index : ℝ))⁻¹ : ℂ) * al D T ((Quotient.out q : La₂) : VC D N N') *
          U D T ((Quotient.out q : La₂) : VC D N N') F z := by
      funext z
      simp only [Iop]
      rw [finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [e]
    apply rep_sum
    intro q
    exact rep_smul (good_mul lam (good_iota lam _ hidx) (good_al lam T _))
      (rep_U _ h (hx _ (Quotient.out q).2))
