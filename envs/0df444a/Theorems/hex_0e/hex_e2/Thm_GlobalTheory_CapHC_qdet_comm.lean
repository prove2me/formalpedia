-- Prove2me | Theorems.hex_0e.hex_e2.Thm_GlobalTheory_CapHC_qdet_comm
-- name    : GlobalTheory.CapHC.qdet_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:04:31.092103+00:00
-- url     : https://prove2.me/theorems/0ee29a1b-2b77-5ad8-8822-20a5b234ac6d
-- title:
--   Cap HC: qdet comm
-- statement:
--   The Cap HC construction uses the qdet comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetBlockLeviCongrModUpperBlockIdeal.lean#L210-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CapelliDetBlockLeviCongrModUpperBlockIdeal.lean#L210-L221

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem GlobalTheory.CapHC.qdet_comm {r m : ℕ} {X : Fin (r + m) → Fin (r + m) → A} (hX : GlRel X) (v w : ℂ) :
    Commute (qdet (fun p q : Fin m => X (Fin.natAdd r p) (Fin.natAdd r q)) v)
      (qdet (fun p q : Fin r => X (Fin.castAdd m p) (Fin.castAdd m q)) w) := by sorry
