-- Prove2me | solution 1 for PI.VolSemiDirect.W.isClosed_Nsub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:51:46.743341+00:00
-- url     : https://prove2.me/submissions/fb1a500e-a42f-4c0f-8945-3087586e6f65

import Mathlib
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_01.hex_2a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_Closed
import Theorems.hex_a0.hex_be.Thm_PI_VolSemiDirect_W_continuous_lin
import Theorems.hex_50.hex_b8.Thm_PI_VolSemiDirect_W_isClosed_spanR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {R}
variable (R)
namespace PI.VolSemiDirect.W
theorem _root_.solution [IsTopologicalRing (R ⊗[F] E)] [T2Space (R ⊗[F] E)] {r : ℕ}
    (P : Frame E n r) : IsClosed (Nsub R σ J P : Set (HA R σ J)) := by
  have hset : (Nsub R σ J P : Set (HA R σ J)) =
      (⋂ b, {g | lin R σ J g (ratV (F := F) R (P.e b)) - ratV (F := F) R (P.e b) ∈
        spanR (F := F) R P.e {a | a < b}}) ∩
      ⋂ v, ⋂ (_ : InXperp R σ J P v), {g | lin R σ J g v - v ∈ spanR (F := F) R P.e Set.univ} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact Iff.rfl
  rw [hset]
  exact (isClosed_iInter fun b => (isClosed_spanR _ _).preimage ((continuous_lin R σ J _).sub continuous_const)).inter
    (isClosed_iInter fun v => isClosed_iInter fun _ =>
      (isClosed_spanR _ _).preimage ((continuous_lin R σ J v).sub continuous_const))
end PI.VolSemiDirect.W
