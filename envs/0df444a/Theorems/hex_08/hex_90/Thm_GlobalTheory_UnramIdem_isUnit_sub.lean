-- Prove2me | Theorems.hex_08.hex_90.Thm_GlobalTheory_UnramIdem_isUnit_sub
-- name    : GlobalTheory.UnramIdem.isUnit_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:41:20.559499+00:00
-- url     : https://prove2.me/theorems/089018d8-9a3a-5690-81c8-37d421123e21
-- title:
--   Unram Idem: is Unit sub
-- statement:
--   The Unram Idem construction uses the is Unit sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedIntegersTensorEqLetterwiseProductAinf.lean#L17-L29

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
variable {O ι : Type} [CommRing O] [Fintype ι]

theorem GlobalTheory.UnramIdem.isUnit_sub [IsDomain O] {m : ℕ} (hm : 0 < m) (hu : IsUnit (m : O)) {a b : O}
    (ha : a ^ m = 1) (hb : b ^ m = 1) (hab : a ≠ b) : IsUnit (a - b) := by sorry
