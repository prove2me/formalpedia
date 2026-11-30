-- Prove2me | Theorems.hex_41.hex_5f.Thm_ExactVacuumAtlas_EinsteinMaxwell_NP_np_ricci_k
-- name    : ExactVacuumAtlas.EinsteinMaxwell.NP.np_ricci_k
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-23T10:24:10.365991+00:00
-- url     : https://prove2.me/theorems/415f76a2-7790-4d7f-bdb8-f90151c563cb
-- title:
--   NP Ricci identity (4.2k), source kept
-- statement:
--   NP Ricci identity (4.2k), source kept
--
--   δρ − δ̄σ = ρ(ᾱ + β) − σ(3α − β̄) + (ρ − ρ̄)τ + (μ − μ̄)κ − Ψ₁ + ½R(l,m). Here barred spin-coefficient symbols denote the B-suffixed, m↔m̄ index-swapped quantities in the formal statement; numerical complex conjugacy is not assumed for a general complex frame.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** NP Ricci (4.2k)，保留源项。
-- source:
--   He Wang, Exact Spacetime Atlas V: From Linearized Einstein–Maxwell Equations to Kerr–Newman Radiation Systems. Local source, no public repository; commit b8cd107a558e153ed41fb4972ac5315499d14778; Atlas/EinsteinMaxwell/NP/NPRicci.lean#L188-L207; SHA-256 ac60d8d4c03ef192711b765ff96839ab1c7b0d06979f363abf6f01f165ba36cf. Registered definitions: mission/PHYSICS_BOUNDARY.md (§K–§M); literature: P. Hintz, arXiv:2609.33661 (v1); Mark–Yang–Zimmerman–Chen, arXiv:1409.5800 (v1).

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_5a.hex_40.Def_Atlas_EinsteinMaxwell_Certificate
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_d0.hex_0e.Def_Atlas_EinsteinMaxwell_NP_Basic
import Definitions.hex_91.hex_2b.Def_Atlas_EinsteinMaxwell_NP_CCalc
import Definitions.hex_7d.hex_22.Def_Atlas_EinsteinMaxwell_NP_FrameConn
import Definitions.hex_60.hex_de.Def_Atlas_EinsteinMaxwell_NP_FrameNull
import Definitions.hex_7c.hex_d8.Def_Atlas_EinsteinMaxwell_NP_KNFrame
import Definitions.hex_92.hex_c2.Def_Atlas_EinsteinMaxwell_NP_NPRicci
import Definitions.hex_e2.hex_5f.Def_Atlas_EinsteinMaxwell_NP_NPScalars
import Definitions.hex_53.hex_5a.Def_Atlas_EinsteinMaxwell_NP_Riemann
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
import Definitions.hex_ff.hex_df.Def_Atlas_Transport_Connection
import Definitions.hex_82.hex_e0.Def_Atlas_Transport_MatrixCalc
open scoped ContDiff Matrix
open Complex
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.NP
variable {g gi : Metric 4} {E Θ : Fin 4 → Fin 4 → Pt 4 → ℂ} {U : Set (Pt 4)}

theorem ExactVacuumAtlas.EinsteinMaxwell.NP.np_ricci_k (hN : NullFrameData g gi E Θ U) {x : Pt 4} (hx : x ∈ U) :
    fdir E 2 (omL g gi E Θ 0 3 2) x - fdir E 3 (omL g gi E Θ 0 2 2) x
      = npRho g gi E Θ x * (npAlphaB g gi E Θ x + npBeta g gi E Θ x)
        - npSigma g gi E Θ x * (3 * npAlpha g gi E Θ x - npBetaB g gi E Θ x)
        + (npRho g gi E Θ x - npRhoB g gi E Θ x) * npTau g gi E Θ x
        + (npMu g gi E Θ x - npMuB g gi E Θ x) * npKappa g gi E Θ x
        - psi1 g gi E x + ricF g gi E 0 2 x / 2 := by sorry
