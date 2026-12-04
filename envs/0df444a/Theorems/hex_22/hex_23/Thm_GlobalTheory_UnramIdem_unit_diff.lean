-- Prove2me | Theorems.hex_22.hex_23.Thm_GlobalTheory_UnramIdem_unit_diff
-- name    : GlobalTheory.UnramIdem.unit_diff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:25.152613+00:00
-- url     : https://prove2.me/theorems/22231589-3b1d-5407-b018-d7a00d102946
-- title:
--   Unram Idem: unit diff
-- statement:
--   The Unram Idem construction uses the unit diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L241-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L241-L251

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
variable {K LL : FinExt l} {ι : Type} [Fintype ι] (emb : ι → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))
omit [Fintype ι]

theorem GlobalTheory.UnramIdem.unit_diff {c : ↥(K0 K)} {M : ℕ} (hM : 0 < M) (hl : ¬ l ∣ M) (hc : c ^ M = 1)
    (hsep : ∀ i j, i ≠ j → emb i c ≠ emb j c) {o : ι → ↥(OL LL)}
    (ho : ∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) (i j : ι) (hij : i ≠ j) : IsUnit (o i - o j) := by sorry
