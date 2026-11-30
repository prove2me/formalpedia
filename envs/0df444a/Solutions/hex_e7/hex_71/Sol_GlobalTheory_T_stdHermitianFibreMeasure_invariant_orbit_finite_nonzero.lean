-- Prove2me | solution 1 for GlobalTheory.T.stdHermitianFibreMeasure_invariant_orbit_finite_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:13:11.641189+00:00
-- url     : https://prove2.me/submissions/5941565b-d541-418c-9bb1-3135db7778d3

import Mathlib
import Definitions.hex_9f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonz
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5c.hex_69.Thm_GlobalTheory_GaugeEx_StdProp_stdX_props


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (s : StdMeas b) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (x : Fin 1 → Fin M → E) (β : F) (ν : Measure (Fin 1 → Fin M → AF F ⊗[F] E)), IsHermND σ J → β ≠ 0 → hE σ J (x 0) (x 0) = algebraMap F E β → IsStdX s σ J β ν → ν {X | qR (AF F) σ J (X 0) ≠ algebraMap F (AF F) β} = 0 ∧ IsInvTup (AF F) σ J ν ∧ OnOrbit (AF F) σ J x ν ∧ IsFiniteMeasureOnCompacts ν ∧ ν ≠ 0 := by
  first | exact @GlobalTheory.GaugeEx.StdProp.stdX_props | exact GlobalTheory.GaugeEx.StdProp.stdX_props | (intros; apply GlobalTheory.GaugeEx.StdProp.stdX_props <;> assumption)
end _root_.GlobalTheory.T
