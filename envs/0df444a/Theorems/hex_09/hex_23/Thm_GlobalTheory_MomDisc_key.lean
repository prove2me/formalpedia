-- Prove2me | Theorems.hex_09.hex_23.Thm_GlobalTheory_MomDisc_key
-- name    : GlobalTheory.MomDisc.key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:45:09.654115+00:00
-- url     : https://prove2.me/theorems/0923e515-d722-433e-b8fa-9a7cfccb59af
-- title:
--   Mom Disc: key
-- statement:
--   The Mom Disc construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L137-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean#L137-L209

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomDisc.key (M : Mdl q) (L' : PeriodPair) (N : ℕ) (hOk : M.Ok) (hc : Nat.Coprime (2 * N) q)
    (hLL : M.L.lattice ≤ L'.lattice) (hN : ∀ x ∈ L'.lattice, (N : ℂ) * x ∈ M.L.lattice)
    (T : Finset ℂ) (T1 : ∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ M.L.lattice)
    (T2 : ∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ M.L.lattice → t = t')
    (T3 : ∀ x ∈ L'.lattice, x ∈ M.L.lattice ∨ ∃ t ∈ T, x - t ∈ M.L.lattice)
    {w w' : ℂ} (hw2 : 2 * w ∈ M.L.lattice) (hw'2 : 2 * w' ∈ M.L.lattice) (hw : w ∉ L'.lattice)
    (hw' : w' ∉ L'.lattice) (hd : w - w' ∉ L'.lattice) :
    ‖M.ι (L'.weierstrassP w' - L'.weierstrassP w)‖ = ‖M.ι (M.c ^ 2)‖ ∧
      ‖M.ι (M.L.weierstrassP w' - M.L.weierstrassP w)‖ = ‖M.ι (M.c ^ 2)‖ := by sorry
