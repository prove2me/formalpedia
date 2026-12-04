-- Prove2me | solution 1 for GlobalTheory.Per.ThetaAut.exists_heis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:27.987308+00:00
-- url     : https://prove2.me/submissions/501b6c6b-eb89-4461-a57d-1bd06ac75fa7

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugationStatement
import Definitions.hex_11.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycleStatement
import Definitions.hex_64.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvariance
import Theorems.hex_f3.hex_3a.Thm_GlobalTheory_Mem_ThetaClosed_isThetaFun_heis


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
theorem _root_.solution (Wl : WeilTied D X T) {V W : HSp D} (hne : V.rank ≠ W.rank) (u : WA V W) (Φ : X.Sch V W) :
    ∃ Φ', Wl.evS V W Φ' = Heisenberg₂ Wl.ψ V W u (Wl.evS V W Φ) := by
  have h1 : Wl.evS V W Φ ∈ {f | IsThetaFun Wl.ψ V W f} := by
    rw [← Wl.evS_range V W hne]; exact ⟨Φ, rfl⟩
  have h2 : Heisenberg₂ Wl.ψ V W u (Wl.evS V W Φ) ∈ Set.range (Wl.evS V W) := by
    rw [Wl.evS_range V W hne]; exact GlobalTheory.Mem.ThetaClosed.isThetaFun_heis Wl.ψ_std h1 u
  exact h2
end GlobalTheory.Per.ThetaAut
