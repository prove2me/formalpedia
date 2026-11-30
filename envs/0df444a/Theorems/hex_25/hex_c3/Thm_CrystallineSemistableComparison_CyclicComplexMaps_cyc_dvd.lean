-- Prove2me | Theorems.hex_25.hex_c3.Thm_CrystallineSemistableComparison_CyclicComplexMaps_cyc_dvd
-- name    : CrystallineSemistableComparison.CyclicComplexMaps.cyc_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:46.361318+00:00
-- url     : https://prove2.me/theorems/25c3edd1-31d6-5438-bab8-7b6018bdfc1b
-- title:
--   Cyclic Complex Maps: cyc dvd
-- statement:
--   The Cyclic Complex Maps construction uses the cyc dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/BocksteinSheafHomotopy/ReductionLemmas.lean#L15-L29

import Mathlib
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_62.hex_81.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_BocksteinLemmas
import Definitions.hex_7f.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinSheafHomotopy_ReductionLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open CrystallineSemistableComparison CrystallineSemistableComparison.CyclicComplexMaps
open GlobalTheory.EtC

theorem CrystallineSemistableComparison.CyclicComplexMaps.cyc_dvd (Q q : ℕ) (hQ : Q ≠ 0) (h : q ∣ Q) :
    Polynomial.cyclotomic Q ℤ ∣ (Polynomial.cyclotomic q ℤ).comp (Polynomial.X ^ (Q / q)) := by sorry
