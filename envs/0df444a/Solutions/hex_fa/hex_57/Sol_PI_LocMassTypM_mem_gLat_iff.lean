-- Prove2me | solution 1 for PI.LocMassTypM.mem_gLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:57.308967+00:00
-- url     : https://prove2.me/submissions/8f350be1-3ae5-4a23-bc69-57c85f54e891

import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_2a.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IsClosedCongruenceSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypM
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol MeasureTheory NumberField IsDedekindDomain
  Topology Filter
open scoped TensorProduct
open PI.LocMassTypW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] t2Space_fv_tensorProduct sc_tensV lc_tensV borel_tensV
variable {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (Λ : Set (Fin n → E))
namespace PI.LocMassTypM
theorem _root_.solution {x : Fv F v} (hx : x ≠ 0) (w : Fin n → Fv F v ⊗[F] E) :
    (∃ y ∈ latLoc (E := E) v Λ, w = sc (E := E) v x • y) ↔
      sc (E := E) v x⁻¹ • w ∈ latLoc (E := E) v Λ := by
  have h1 : sc (E := E) v x⁻¹ * sc (E := E) v x = 1 := by
    unfold sc
    rw [Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hx, one_mul]
    rfl
  have h2 : sc (E := E) v x * sc (E := E) v x⁻¹ = 1 := by
    rw [mul_comm, h1]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [smul_smul, h1, one_smul]
  · intro hw
    exact ⟨_, hw, by rw [smul_smul, h2, one_smul]⟩
end PI.LocMassTypM
