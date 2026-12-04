-- Prove2me | solution 1 for GlobalTheory.GaugeTransport.mem_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:49.255732+00:00
-- url     : https://prove2.me/submissions/686913f6-52f6-4e5a-af5e-bcecf6ff835c

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
open Formalism.UG
namespace GlobalTheory.GaugeTransport
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] {n m : ℕ} {S : Subring R} {S' : Subring R'}
    (X : Set (Fin m → R')) (L : Submodule S (Fin n → R)) (Ψ : (Fin m → R') →+ (Fin n → R)) (ρ : R' → R)
    (hρ : ∀ s ∈ S', ρ s ∈ S) (hΨ : ∀ r w, Ψ (r • w) = ρ r • Ψ w) (hX : ∀ x ∈ X, Ψ x ∈ L) :
    ∀ w ∈ Submodule.span S' X, Ψ w ∈ L := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Subring.smul_def, hΨ]
    exact L.smul_mem ⟨_, hρ _ c.2⟩ ha
end GlobalTheory.GaugeTransport
