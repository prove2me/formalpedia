-- Prove2me | solution 1 for PI.LocMassTypW.uo_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:19.493511+00:00
-- url     : https://prove2.me/submissions/f932e568-2b9b-4d00-b77d-d70c33aaada7

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Theorems.hex_b2.hex_0f.Thm_PI_LocMassTypW_nat_osmul1
import Theorems.hex_18.hex_a9.Thm_P2M_PI_LocMassTypW_sc_mul__5f13a6e7f657
import Theorems.hex_9b.hex_43.Thm_PI_LocMassTypW_mem_oev_iff
import Theorems.hex_08.hex_29.Thm_PI_LocMassTypW_oev_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
  {Λ : Set (Fin n → E)}
namespace PI.LocMassTypW
theorem _root_.solution {r g : ℕ} (hg : (g : Fv F v) ≠ 0) {u b : UIdx r → Fv F v ⊗[F] E}
    (hu : u ∈ UO (E := E) v r) (hb : b ∈ UOgS (E := E) v g r) : u + b ∈ UO (E := E) v r := by
  intro p
  rw [Pi.add_apply, mul_add]
  refine oev_add v (hu p) ?_
  have e : sc (E := E) v ((alp v r p.1.1)⁻¹ * alp v r p.1.2) = sc (E := E) v (g : Fv F v) *
      sc (E := E) v ((alp v r p.1.1)⁻¹ * alp v r p.1.2 * (g : Fv F v)⁻¹) := by
    rw [sc_mul', mul_comm (g : Fv F v), mul_assoc, inv_mul_cancel₀ hg, mul_one]
  rw [e, mul_assoc, ← nat_osmul1]
  have hb' := hb p
  rw [mem_oev_iff] at hb' ⊢
  exact Submodule.smul_mem _ _ hb'
end PI.LocMassTypW
