-- Prove2me | solution 1 for GlobalTheory.ClassRegroup.finCl_regroup_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:12:50.042229+00:00
-- url     : https://prove2.me/submissions/ed639cb0-a205-4d4d-8e30-a7535f6b3830

import Mathlib
import Definitions.hex_58.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ClassSumIntegral
import Definitions.hex_97.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GamOrdNeZero
import Definitions.hex_ff.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPart
import Definitions.hex_81.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralEqVolMulSum
import Theorems.hex_dc.hex_60.Thm_GlobalTheory_ClassRegroup_finCl_regroup
import Theorems.hex_fd.hex_8e.Thm_GlobalTheory_ClassRegroup_sum_pi_regroup
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_FunObj_finite_finCl_and_gamOrd
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Formalism.L2.Theta
open Formalism.IndefR
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRegroup
open GlobalTheory.FunObj
variable {D : D7}
namespace GlobalTheory.ClassRegroup
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (V : ι → HSp D)
    (hV : ∀ v, ∀ φ : D.host.E →+* ℂ, ((V v).gram.map φ).PosDef) {K K'' : ∀ v, Subgroup (GL (Fin (V v).rank) (Lev.EAf D))}
    (hK : ∀ v, IsCO (V v) (K v)) (hK'' : ∀ v, IsCO (V v) (K'' v)) (hle : ∀ v, K'' v ≤ K v)
    {μ : ∀ v, Measure (GA D (V v))} {𝓕 : ∀ v, Set (GA D (V v))} (hμ : ∀ v, Links.IsMeasDef (V v) (K v) (μ v) (𝓕 v))
    (f : (∀ v, GfC (V v)) → ℂ) (hf : IsInvAt V K f) :
    ∑ᶠ c : (∀ v, FinCl (V v) (K'' v)),
        (∏ v, ((μ v ((K'' v).comap (Lev.finE (V v)))).toReal : ℂ) * ((gamOrd (V v) (K'' v) (Quotient.out (c v)) : ℂ))⁻¹) *
          f (fun v => Quotient.out (c v)) =
      ∑ᶠ c : (∀ v, FinCl (V v) (K v)), (∏ v, ((gamOrd (V v) (K v) (Quotient.out (c v)) : ℂ))⁻¹) * f (fun v => Quotient.out (c v)) := by
  letI : ∀ v, Fintype (FinCl (V v) (K v)) := fun v => @Fintype.ofFinite _ (finite_finCl_and_gamOrd (V v) (K v) (hV v) (hK v)).1
  letI : ∀ v, Fintype (FinCl (V v) (K'' v)) := fun v =>
    @Fintype.ofFinite _ (finite_finCl_and_gamOrd (V v) (K'' v) (hV v) (hK'' v)).1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine sum_pi_regroup (X := fun v => GfC (V v)) (A := fun v => FinCl (V v) (K'' v)) (B := fun v => FinCl (V v) (K v)) (fun v c => ((μ v ((K'' v).comap (Lev.finE (V v)))).toReal : ℂ) *
      ((gamOrd (V v) (K'' v) (Quotient.out c) : ℂ))⁻¹) (fun v c => Quotient.out c)
    (fun v c => ((gamOrd (V v) (K v) (Quotient.out c) : ℂ))⁻¹) (fun v c => Quotient.out c)
    (fun v g => (∀ γ ∈ ratFin (V v), ∀ z, g (γ * z) = g z) ∧ ∀ k ∈ (K v).comap (finG (V v)), ∀ z, g (z * k) = g z) ?_ f hf
  rintro v g ⟨hl, hr⟩
  have := (finCl_regroup (V v) (hV v) (hK v) (hK'' v) (hle v) (hμ v) g hl hr).2
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at this
  exact this
end GlobalTheory.ClassRegroup
