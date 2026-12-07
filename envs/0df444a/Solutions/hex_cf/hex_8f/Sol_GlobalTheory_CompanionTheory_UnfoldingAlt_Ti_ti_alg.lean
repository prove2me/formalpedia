-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnfoldingAlt.Ti.ti_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:15:33.722416+00:00
-- url     : https://prove2.me/submissions/8acb3764-dfa7-490a-ab64-a4b0aa6861bd

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_1d.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransposeInvProperties
import Theorems.hex_04.hex_1a.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_mul
import Theorems.hex_d3.hex_14.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_ti
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_diagonal
import Theorems.hex_9f.hex_92.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_Ti_ti_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
namespace GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
theorem _root_.solution : (∀ (R : Type) [CommRing R] (n : ℕ) (g h : GL (Fin n) R), ti (g * h) = ti g * ti h ∧ ti (ti g) = g) ∧
  (∀ γ : GL (Fin 3) ℚ, ti (dia γ) = dia (ti γ)) ∧ (∀ γ : GL (Fin 2) ℚ, ti (dia2 γ) = dia2 (ti γ)) ∧
  Continuous (ti : G3 → G3) ∧ Continuous (ti : G2 → G2) :=
  ⟨fun _ _ _ g h => ⟨ti_mul g h, ti_ti g⟩, ti_diagonal, ti_diagonal, ti_cont, ti_cont⟩
end GlobalTheory.CompanionTheory.UnfoldingAlt.Ti
