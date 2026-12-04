-- Prove2me | solution 1 for GlobalTheory.T.orthonormalLocalBasis_coordinates_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:06:52.991237+00:00
-- url     : https://prove2.me/submissions/e9c0506d-31d8-4de6-a965-6dfb4893790a

import Mathlib
import Definitions.hex_05.hex_00.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasisCoordinatesDual
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_e4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasisCoordinatesDualStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_a2.hex_ed.Thm_GlobalTheory_KerStd_HypCoord_hK_gK_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p), UnrOK (MaximalUnramifiedExtension p) p σ → (IsResidueClassZero D p ∨ IsSg D p) → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E), StdBases D lam L P → StdBases D lam L' P' → ∀ (r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), Formalism.L2.KerInert.RepFrame.LamONB D lam b → ∀ w z a b₀ a₁ b₁, ∑ i, hK D lam P P' b w a b₀ i * gK D lam P P' b z a₁ b₁ i = if w = z ∧ a = a₁ ∧ b₀ = b₁ then 1 else 0 := by
  first | exact @GlobalTheory.KerStd.HypCoord.hK_gK_dual | exact GlobalTheory.KerStd.HypCoord.hK_gK_dual | (intros; apply GlobalTheory.KerStd.HypCoord.hK_gK_dual <;> assumption)
end _root_.GlobalTheory.T
