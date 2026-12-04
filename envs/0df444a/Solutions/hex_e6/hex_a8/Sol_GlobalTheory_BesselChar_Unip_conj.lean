-- Prove2me | solution 1 for GlobalTheory.BesselChar.Unip.conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:50:24.579491+00:00
-- url     : https://prove2.me/submissions/4c2258c8-e6f3-461b-ac8b-3015b1871335

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Theorems.hex_71.hex_03.Thm_GlobalTheory_BesselChar_conj_cols
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_BesselChar_conj_vec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BesselChar
variable {R : Type} [CommRing R] {n ρ : ℕ}
namespace GlobalTheory.BesselChar
namespace Unip
theorem _root_.solution {E : Matrix (Fin n) (Fin ρ) R} {K : Matrix (Fin ρ) (Fin n) R} {M G G' : Matrix (Fin n) (Fin n) R}
    (h : Unip E K M) (hG : G * E = E) (hG' : G' * E = E) (hGG : G * G' = 1) (hK : K * G' = K) :
    Unip E K (G * M * G') := by
  obtain ⟨⟨T, hT, e⟩, h2⟩ := h
  refine ⟨⟨T, hT, conj_cols hG hG' e⟩, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := h2 (G' *ᵥ y) (by rw [Matrix.mulVec_mulVec, hK, hy])
  exact ⟨a, conj_vec hG hGG ha⟩
end Unip
end GlobalTheory.BesselChar
