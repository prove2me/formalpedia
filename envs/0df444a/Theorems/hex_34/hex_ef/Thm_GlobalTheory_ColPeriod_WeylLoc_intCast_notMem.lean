-- Prove2me | Theorems.hex_34.hex_ef.Thm_GlobalTheory_ColPeriod_WeylLoc_intCast_notMem
-- name    : GlobalTheory.ColPeriod.WeylLoc.intCast_notMem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:49.170872+00:00
-- url     : https://prove2.me/theorems/34ef2386-92de-54dc-99e0-d0ce8150549b
-- title:
--   Weyl Loc: int Cast not Mem
-- statement:
--   The Weyl Loc construction uses the int Cast not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NabLeDelOfLocal.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NabLeDelOfLocal.lean#L23-L30

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_7f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NabLeDelOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.WeylLoc
open NumberField IsDedekindDomain MvPolynomial Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]

theorem GlobalTheory.ColPeriod.WeylLoc.intCast_notMem {p : ℕ} (hp : p.Prime) (w : HeightOneSpectrum (𝓞 K)) (hw : (p : 𝓞 K) ∈ w.asIdeal) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) : (c : 𝓞 K) ∉ w.asIdeal := by sorry
