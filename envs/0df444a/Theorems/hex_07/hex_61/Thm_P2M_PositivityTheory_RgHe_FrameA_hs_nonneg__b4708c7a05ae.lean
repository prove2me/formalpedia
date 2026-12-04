-- Prove2me | Theorems.hex_07.hex_61.Thm_P2M_PositivityTheory_RgHe_FrameA_hs_nonneg__b4708c7a05ae
-- name    : P2M_PositivityTheory_RgHe_FrameA_hs_nonneg__b4708c7a05ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:03:31.983682+00:00
-- url     : https://prove2.me/theorems/0761370f-fbd7-547b-bbd4-7775e1423538
-- title:
--   P2 M Positivity Theory Rg He Frame A hs nonneg  b4708c7a05ae: P2 M Positivity Theory Rg He Frame A hs nonneg  b4708c7a05ae
-- statement:
--   The P2 M Positivity Theory Rg He Frame A hs nonneg  b4708c7a05ae construction uses the P2 M Positivity Theory Rg He Frame A hs nonneg  b4708c7a05ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/EmbeddedFrames/Assembly.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/EmbeddedFrames/Assembly.lean#L22-L23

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
import Theorems.hex_98.hex_77.Thm_P2M_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_hs_nonneg__00ab320385b4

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

theorem P2M_PositivityTheory_RgHe_FrameA_hs_nonneg__b4708c7a05ae {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hs A := by sorry

alias «PositivityTheory».«RgHe».«FrameA».«hs_nonneg'» := P2M_PositivityTheory_RgHe_FrameA_hs_nonneg__b4708c7a05ae
