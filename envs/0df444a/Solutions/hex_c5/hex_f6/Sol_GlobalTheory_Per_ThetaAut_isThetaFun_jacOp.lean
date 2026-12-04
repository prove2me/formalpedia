-- Prove2me | solution 1 for GlobalTheory.Per.ThetaAut.isThetaFun_jacOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:41:14.546558+00:00
-- url     : https://prove2.me/submissions/c2bce148-ff07-4450-921a-7f1e23975489

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_11.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycleStatement
import Definitions.hex_64.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvariance
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_Per_ThetaAut_exists_heis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per GlobalTheory.Per.ThetaAut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.Per.ThetaAut
theorem _root_.solution (Wl : WeilTied D X T) {L A : HSp D} (hne : L.rank ≠ A.rank) (c : D.host.E)
    (a : Fin A.rank → AE D) (t : AE D) (Φ : X.Sch L A) :
    IsThetaFun Wl.ψ L A (jacOp Wl.ψ L A c a t (Wl.evS L A Φ)) := by
  obtain ⟨Φ', h⟩ := exists_heis Wl hne (tPt L A c a) Φ
  have h2 : jacOp Wl.ψ L A c a t (Wl.evS L A Φ) ∈ Set.range (Wl.evS L A) :=
    ⟨Wl.ψ (cenCo L c t) • Φ', by rw [map_smul, h]; rfl⟩
  rw [Wl.evS_range L A hne] at h2
  exact h2
end GlobalTheory.Per.ThetaAut
