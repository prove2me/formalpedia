-- Prove2me | solution 1 for GlobalTheory.T.adelic_quaternion_neighbourhood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:19:36.79858+00:00
-- url     : https://prove2.me/submissions/d3d9b60d-610e-4616-8638-a4e5df27ed0c

import Mathlib
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_b4.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhoodStatement
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CompanionTheory_PlaneSA_Box_basic_nhd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (a : Q d β (AF F)), ∀ V ∈ 𝓝 a,
  ∃ T : Finset (Pl F), ∃ U : (u : Pl F) → Set (Q d β (Kp u)),
    (∀ u, U u ∈ 𝓝 (qmap (proj u) a)) ∧ (∀ w : InfinitePlace F, (Sum.inl w : Pl F) ∈ T) ∧
    ∀ b : Q d β (AF F), (∀ u ∈ T, qmap (proj u) b ∈ U u) →
      (∀ v : HeightOneSpectrum (𝓞 F), (Sum.inr v : Pl F) ∉ T → IntQ v (qmap (proj (Sum.inr v)) b)) → b ∈ V := by
  first | exact @GlobalTheory.CompanionTheory.PlaneSA.Box.basic_nhd | exact GlobalTheory.CompanionTheory.PlaneSA.Box.basic_nhd | (intros; apply GlobalTheory.CompanionTheory.PlaneSA.Box.basic_nhd <;> assumption)
end _root_.GlobalTheory.T
