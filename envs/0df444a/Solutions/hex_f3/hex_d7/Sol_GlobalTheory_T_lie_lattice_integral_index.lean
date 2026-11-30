-- Prove2me | solution 1 for GlobalTheory.T.lie_lattice_integral_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:33:01.101716+00:00
-- url     : https://prove2.me/submissions/e933d110-730b-4a09-b389-84b22fd3e763

import Mathlib
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndex
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_2e.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeIntegralIndexStatement
import Theorems.hex_0d.hex_65.Thm_GlobalTheory_TamPos_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Λ : Submodule (𝓞 E) (Fin r → E)) (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E), SelfDualLat G Λ → (∀ i, e i ∈ lieLat G Λ) → LinearIndependent (maximalRealSubfield E) e → lieInt (IsCMField.complexConj E).toAlgHom Gᵀ Λ = lieLat G Λ ∧ (Submodule.span (𝓞 (maximalRealSubfield E)) (Set.range e)).toAddSubgroup.relIndex (lieLat G Λ) ≠ 0 ∧ ∀ v, 0 < locFactor E r v := by
  first | exact @GlobalTheory.TamPos.main | exact GlobalTheory.TamPos.main | (intros; apply GlobalTheory.TamPos.main <;> assumption)
end _root_.GlobalTheory.T
