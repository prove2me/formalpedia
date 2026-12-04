-- Prove2me | Theorems.hex_0e.hex_65.Thm_GlobalTheory_JetTieCompare_isRBasis_of_locBasis
-- name    : GlobalTheory.JetTieCompare.isRBasis_of_locBasis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:12.897261+00:00
-- url     : https://prove2.me/theorems/0e653734-3f87-5637-94c3-080bfb17049f
-- title:
--   Jet Tie Compare: is RBasis of loc Basis
-- statement:
--   The Jet Tie Compare construction uses the is RBasis of loc Basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsRBasisOfLocBasis.lean#L127-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsRBasisOfLocBasis.lean#L127-L157

import Mathlib
import Definitions.hex_41.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetEntries
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.JetTieCompare
open GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetEntries (IsRBasis)
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.JetTieCompare.isRBasis_of_locBasis (D : D7) (ρ : D.host.E →+* ℂ_[p]) {N : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {P : Matrix (Fin N) (Fin N) D.host.E} (h : TaylorLogMetric.LocBasisW D ρ L P) : IsRBasis D ρ L (P.map ρ) := by sorry
