-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassMass.HX.tcoord_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:53.757971+00:00
-- url     : https://prove2.me/submissions/04602105-76fd-4db5-b12c-f8396ae9aabe

import Definitions.hex_69.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_PHermT
import Definitions.hex_08.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassMass_TcoordBound
import Theorems.hex_77.hex_95.Thm_PI_UnitaryGroupMassFormula_UJClassMass_HX_intInt
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_4c.Thm_PI_UnitaryGroupMassFormula_UJClassMass_tcoord_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField PI.UJClassFin PI.UJClassMass Formalism.HermitianLatticesTheory IsDedekindDomain
open scoped TensorProduct
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassMass
open PI.UnitaryGroupMassFormula.UJClassMass.HX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PI.UnitaryGroupMassFormula.UJClassMass.HX
theorem _root_.solution {ι : Type} (B : Module.Basis ι F E) (m : ℤ)
    (hm : ∀ x ∈ PI.UnitaryApproxDefs.intOE E, ∀ k, IsIntegral ℤ ((m : F) * B.coord k x)) (t : HeightOneSpectrum (𝓞 F))
    (c : 𝓞 F) (k : ι) {s : E ⊗[F] t.adicCompletion F} (hs : s ∈ tensA (E := E) t) :
    ∃ u ∈ t.adicCompletionIntegers F, (m : t.adicCompletion F) *
        tcoord B k (t.adicCompletion F) (PI.UnitaryApproxDefs.inclE (F := F) (t.adicCompletion F) (algebraMap F E (c : F)) * s) =
      algebraMap F (t.adicCompletion F) (c : F) * u := by
  induction hs using AddSubgroup.closure_induction with
  | mem s hs' =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hs'
    refine ⟨algebraMap F (t.adicCompletion F) ((m : F) * B.coord k x) * y,
      mul_mem (intInt t (hm x hx k)) hy, ?_⟩
    have e1 : PI.UnitaryApproxDefs.inclE (F := F) (t.adicCompletion F) (algebraMap F E (c : F)) *
        (x ⊗ₜ[F] y) = (algebraMap F E (c : F) * x) ⊗ₜ[F] y := by
      simp [PI.UnitaryApproxDefs.inclE, Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1, tcoord_tmul, ← Algebra.smul_def (c : F) x, map_smul, smul_eq_mul, Algebra.smul_def]
    simp only [map_mul, map_intCast]
    ring
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u1, hu1, e1⟩ := ha
    obtain ⟨u2, hu2, e2⟩ := hb
    refine ⟨u1 + u2, add_mem hu1 hu2, ?_⟩
    rw [mul_add, map_add, mul_add, e1, e2, mul_add]
  | neg a _ ha =>
    obtain ⟨u1, hu1, e1⟩ := ha
    refine ⟨-u1, neg_mem hu1, ?_⟩
    rw [mul_neg, map_neg, mul_neg, e1, mul_neg]
end PI.UnitaryGroupMassFormula.UJClassMass.HX
