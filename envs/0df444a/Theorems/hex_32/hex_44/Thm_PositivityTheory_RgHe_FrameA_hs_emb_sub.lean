-- Prove2me | Theorems.hex_32.hex_44.Thm_PositivityTheory_RgHe_FrameA_hs_emb_sub
-- name    : PositivityTheory.RgHe.FrameA.hs_emb_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:04:12.987473+00:00
-- url     : https://prove2.me/theorems/324447c1-a2da-5137-84ae-078bb3198be6
-- title:
--   Frame A: hs emb sub
-- statement:
--   The Frame A construction uses the hs emb sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/EmbeddedFrames/Assembly.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/EmbeddedFrames/Assembly.lean#L25-L35

import Definitions.hex_1a.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_OccSome
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Definitions.hex_82.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HilbertSchmidtNormSubmultiplicativeStatement
import Definitions.hex_94.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutatorCoerciveOnAnnihilatorStatement
import Definitions.hex_eb.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantAnnihilatingVectorZeroStatement
import Definitions.hex_65.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFractionCoefficientSignsStatement
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParityStatement
import Definitions.hex_ab.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryInterlacingRealizationStatement
import Definitions.hex_30.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDiagonalBlockConjugateFormulaStatement
import Definitions.hex_e0.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Formalism.REAL
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.FrameA
open PositivityTheory.RgHe.Frame PositivityTheory.UnitaryDecomposition
variable {n : ℕ} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}

theorem PositivityTheory.RgHe.FrameA.hs_emb_sub (a : Matrix (Fin n) (Fin n) ℂ) : hs (emb e a - 1) = hs (a - 1) := by sorry
