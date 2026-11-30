-- Prove2me | solution 1 for PI.LocMassTypW.ssub_frU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:06:50.029964+00:00
-- url     : https://prove2.me/submissions/99a7a400-7b0e-4afa-b0f8-bb0b03641e75

import Definitions.hex_6a.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxGrp
import Definitions.hex_0b.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxAbs
import Definitions.hex_39.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_IsTopRingTens
import Definitions.hex_61.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_IdxStep
import Theorems.hex_55.hex_37.Thm_PI_LocMassTypW_sum_uMat
import Theorems.hex_e3.hex_21.Thm_PI_LocMassTypW_sum_dite_lt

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
theorem _root_.solution {r : ℕ} (P : Frame E n r) {s : HA (Fv F v) σ J}
    (hs : s ∈ Ssub (Fv F v) σ J P) : ∃ u : UIdx r → Fv F v ⊗[F] E, ∀ b,
      lin (Fv F v) σ J s (ratV (F := F) (Fv F v) (F0 P b)) =
        ∑ a, uMat v u a b • ratV (F := F) (Fv F v) (F0 P a) := by
  have hs' : UniC (Fv F v) σ J (F0 P) s := hs
  have hc : ∀ b : Fin (r + 1), ∃ c : {a // a ∈ {a : Fin (r + 1) | a < b}} → Fv F v ⊗[F] E,
      ∑ i, c i • ratV (F := F) (Fv F v) (F0 P i) =
        lin (Fv F v) σ J s (ratV (F := F) (Fv F v) (F0 P b)) - ratV (F := F) (Fv F v) (F0 P b) :=
    fun b => (Fintype.mem_span_image_iff_exists_fun _).1 (hs' b)
  choose c hc using hc
  refine ⟨fun p => c p.1.2 ⟨p.1.1, p.2⟩, fun b => ?_⟩
  rw [sum_uMat]
  have := sum_dite_lt b (c b) (fun a => ratV (F := F) (Fv F v) (F0 P a))
  rw [this, hc b]
  abel
end PI.LocMassTypW
