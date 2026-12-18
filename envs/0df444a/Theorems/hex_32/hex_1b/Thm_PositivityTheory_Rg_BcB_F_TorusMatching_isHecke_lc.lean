-- Prove2me | Theorems.hex_32.hex_1b.Thm_PositivityTheory_Rg_BcB_F_TorusMatching_isHecke_lc
-- name    : PositivityTheory.Rg.BcB.F.TorusMatching.isHecke_lc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:46:34.700521+00:00
-- url     : https://prove2.me/theorems/321b2fc6-08cb-59a9-a2bb-795b5e474e97
-- title:
--   Torus Matching: is Hecke lc
-- statement:
--   The Torus Matching construction uses the is Hecke lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/MatchTorusOfTwistedMatching.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/MatchTorusOfTwistedMatching.lean#L27-L33

import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_73.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingTransferOf
import Definitions.hex_f3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgEqZeroOfInfiniteRange
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Definitions.hex_93.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetMultiplication
import Definitions.hex_b7.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchTorusOfTwistedMatching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open PositivityTheory.Rg.BcB.F.Eig (lconv)
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.TorusMatching

theorem PositivityTheory.Rg.BcB.F.TorusMatching.isHecke_lc {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {L : Subgroup G}
    (ho : IsOpen (L : Set G)) {f : G → ℂ} (h : IsHecke L f) : IsLocallyConstant f := by sorry
