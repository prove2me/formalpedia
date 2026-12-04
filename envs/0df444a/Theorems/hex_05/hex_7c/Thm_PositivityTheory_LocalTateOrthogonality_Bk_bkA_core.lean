-- Prove2me | Theorems.hex_05.hex_7c.Thm_PositivityTheory_LocalTateOrthogonality_Bk_bkA_core
-- name    : PositivityTheory.LocalTateOrthogonality.Bk.bkA_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:11:07.674133+00:00
-- url     : https://prove2.me/theorems/057c6225-e340-52af-8086-d69588523609
-- title:
--   Bk: bk A core
-- statement:
--   The Bk construction uses the bk A core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/LocalBoundOfAllInputs.lean#L119-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EulerCharacteristicCounts/LocalBoundOfAllInputs.lean#L119-L143

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_94.hex_49.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecordsStatement
import Definitions.hex_c1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecordsStatement
import Definitions.hex_c7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_Adm8AllRecordsStatement
import Definitions.hex_c4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAllStatement
import Definitions.hex_36.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExactStatement
import Definitions.hex_e0.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEulerStatement
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
noncomputable section
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk

theorem PositivityTheory.LocalTateOrthogonality.Bk.bkA_core (D : D7) (h8 : LocalSituation.adm8 D) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (hL : DualL ((D.loc l).PD K))
    (hEu : ∀ (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O]
      [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O →
      ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL),
        IsDual1 ((D.loc l).PD K) A.ρ A'.ρ P →
        finrank LL (H1V A.ρ) ≤
          finrank LL ↥(H0V A.ρ) + finrank LL ↥(H0V A'.ρ) + finrank ℚ_[l] ↥K.1 * finrank LL A.V)
    (hdim : LocalSituation.bkADim ((D.loc l).PD K)) : bkACore ((D.loc l).PD K) := by sorry
