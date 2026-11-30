-- Prove2me | Theorems.hex_29.hex_28.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_hasDerivAt_coframe_of
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.hasDerivAt_coframe_of
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:18:57.633465+00:00
-- url     : https://prove2.me/theorems/292854d0-83a6-4c59-9230-adadff0883e8
-- title:
--   Coframe variation δθ = −ΘBΘ
-- statement:
--   Coframe variation δθ = −ΘBΘ
--
--   For a jointly C^∞ coframe family dual to a frame family on W: ε ↦ Θ_ε has derivative coVar (Θ 0) B = −Θ B Θ (derivative of Θ_ε E_ε = 1).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 余标架变分 δθ=−ΘBΘ。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/V03Family.lean#L104-L145; SHA-256 f001c2ffe97be7cb54821fc20999d8e3421a6ca079fc1d83110f9ad9b80590e4. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_5a.hex_40.Def_Atlas_EinsteinMaxwell_Certificate
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_d0.hex_0e.Def_Atlas_EinsteinMaxwell_NP_Basic
import Definitions.hex_00.hex_cd.Def_Atlas_EinsteinMaxwell_NP_Bianchi
import Definitions.hex_91.hex_2b.Def_Atlas_EinsteinMaxwell_NP_CCalc
import Definitions.hex_7d.hex_22.Def_Atlas_EinsteinMaxwell_NP_FrameConn
import Definitions.hex_60.hex_de.Def_Atlas_EinsteinMaxwell_NP_FrameNull
import Definitions.hex_f6.hex_8c.Def_Atlas_EinsteinMaxwell_NP_KNComm
import Definitions.hex_ea.hex_e0.Def_Atlas_EinsteinMaxwell_NP_KNFaraday
import Definitions.hex_7c.hex_d8.Def_Atlas_EinsteinMaxwell_NP_KNFrame
import Definitions.hex_6b.hex_09.Def_Atlas_EinsteinMaxwell_NP_KNSpin
import Definitions.hex_a6.hex_e6.Def_Atlas_EinsteinMaxwell_NP_KNWeyl
import Definitions.hex_49.hex_16.Def_Atlas_EinsteinMaxwell_NP_ModeOperators
import Definitions.hex_b8.hex_d6.Def_Atlas_EinsteinMaxwell_NP_NPBianchi
import Definitions.hex_82.hex_d3.Def_Atlas_EinsteinMaxwell_NP_NPMaxwell
import Definitions.hex_92.hex_c2.Def_Atlas_EinsteinMaxwell_NP_NPRicci
import Definitions.hex_e2.hex_5f.Def_Atlas_EinsteinMaxwell_NP_NPScalars
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_dd.hex_b3.Def_Atlas_EinsteinMaxwell_NP_V03Family
import Definitions.hex_5e.hex_e9.Def_Atlas_EinsteinMaxwell_Variation_Defs
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
import Definitions.hex_7b.hex_bb.Def_Hintz2026_Core
import Definitions.hex_df.hex_e4.Def_Hintz2026_Domain
import Definitions.hex_85.hex_fb.Def_Hintz2026_System1
import Definitions.hex_9c.hex_35.Def_Hintz2026_System4
open Complex Filter Topology
open scoped ComplexConjugate Matrix ContDiff
open ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.Variation

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.hasDerivAt_coframe_of {E Θ : ℝ → Fin 4 → Fin 4 → Pt 4 → ℂ} {B : Fin 4 → Fin 4 → Pt 4 → ℂ}
    {W : Set (ℝ × Pt 4)} (hW : IsOpen W) (hΘs : ∀ C ν, ContDiffOn ℝ ∞ (fun p : ℝ × Pt 4 => Θ p.1 C ν p.2) W)
    (hdual : ∀ p ∈ W, coMat (Θ p.1) p.2 * frMat (E p.1) p.2 = 1) {x : Pt 4} (hx : ((0 : ℝ), x) ∈ W)
    (hB : ∀ A μ, HasDerivAt (fun ε => E ε A μ x) (B A μ x) 0) (C ν : Fin 4) :
    HasDerivAt (fun ε => Θ ε C ν x) (coVar (Θ 0) B C ν x) 0 := by sorry
