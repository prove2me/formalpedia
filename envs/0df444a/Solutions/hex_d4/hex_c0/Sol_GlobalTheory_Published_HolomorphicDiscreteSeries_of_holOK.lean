-- Prove2me | solution 1 for GlobalTheory.Published.HolomorphicDiscreteSeries.of_holOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:41:04.67865+00:00
-- url     : https://prove2.me/submissions/21a2f2d5-9836-4180-b6e6-48b2a43ed1e5

import Mathlib
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Theorems.hex_da.hex_33.Thm_GlobalTheory_HolDS_isHCParam_holPar
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants Formalism.L2.Theta
open GlobalTheory GlobalTheory.Published
namespace GlobalTheory.Published
namespace HolomorphicDiscreteSeries
theorem _root_.solution (hp : HolomorphicDiscreteSeries) {p q : ℕ} {κ : Fin p ⊕ Fin q → ℤ}
    (h : Formalism.L2.NTheta.HolOK p q κ) {n : ℕ} {lam : Fin n → ℝ} {ε : Fin n → Bool}
    (he : IsEnum (Formalism.L2.NTheta.holPar p q κ) lam ε) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsDS ε lam σ) : GlobalTheory.HolDS.IsLowestWeightOver ε lam σ :=
  hp n ε lam (GlobalTheory.HolDS.isHCParam_holPar h he).1 (GlobalTheory.HolDS.isHCParam_holPar h he).2 H σ hσ
end HolomorphicDiscreteSeries
end GlobalTheory.Published
