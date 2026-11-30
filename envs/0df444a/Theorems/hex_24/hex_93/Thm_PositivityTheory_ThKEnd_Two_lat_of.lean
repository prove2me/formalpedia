-- Prove2me | Theorems.hex_24.hex_93.Thm_PositivityTheory_ThKEnd_Two_lat_of
-- name    : PositivityTheory.ThKEnd.Two.lat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:38:03.971675+00:00
-- url     : https://prove2.me/theorems/24932bb3-fe81-5a2f-a3a2-c489d0c6b8f3
-- title:
--   Two: lat of
-- statement:
--   The Two construction uses the lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L220-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/SignatureSplitting/NonarchFiniteAdeleRing.lean#L220-L236

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (Φ : R ≃+* AdeleRing (𝓞 K) K)
  (hΦ : Continuous Φ) (hΦ' : Continuous Φ.symm) {inc : K →+* R} (hi : ∀ x, Φ (inc x) = algebraMap K _ x)
include hΦ hΦ' hi

theorem PositivityTheory.ThKEnd.Two.lat_of : Lat (inc.toAddMonoidHom.toMultiplicative).range := by sorry
