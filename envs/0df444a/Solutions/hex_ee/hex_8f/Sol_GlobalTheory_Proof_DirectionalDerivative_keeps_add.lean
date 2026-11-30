-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.keeps_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:00:06.974479+00:00
-- url     : https://prove2.me/submissions/616ff406-340a-41d0-b8d7-745f6719b7c6

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_20.hex_2d.Thm_GlobalTheory_Proof_DirectionalDerivative_dirDer_add
import Theorems.hex_68.hex_5a.Thm_GlobalTheory_Proof_DirectionalDerivative_jetsInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
variable (Y : Submodule (𝓞 D.host.E) (Matrix (Fin N') (Fin N) D.host.E))
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution {v w : D.what₂.Tau × Fin N' × Fin N → ℂ_[p]} (hv : Keeps D lam Y v) (hw : Keeps D lam Y w) :
    Keeps D lam Y (v + w) := by
  intro G hG
  have h1 := hv G hG
  have h2 := hw G hG
  rw [jetsInt_iff] at h1 h2 ⊢
  intro l hl
  rw [dirDer_add, LinearMap.add_apply, map_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 l hl) (h2 l hl))
end GlobalTheory.Proof.DirectionalDerivative
