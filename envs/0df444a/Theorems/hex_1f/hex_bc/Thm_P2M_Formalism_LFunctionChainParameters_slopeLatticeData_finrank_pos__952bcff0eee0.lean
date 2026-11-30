-- Prove2me | Theorems.hex_1f.hex_bc.Thm_P2M_Formalism_LFunctionChainParameters_slopeLatticeData_finrank_pos__952bcff0eee0
-- name    : P2M_Formalism_LFunctionChainParameters_slopeLatticeData_finrank_pos__952bcff0eee0
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:14:36.286889+00:00
-- url     : https://prove2.me/theorems/1fbc39d3-4e45-4c53-ab90-a692c075b056
-- title:
--   P2 M Formalism LFunction Chain Parameters slope Lattice Data finrank pos  952bcff0eee0: P2 M Formalism LFunction Chain Parameters slope Lattice Data finrank pos  952bcff0eee0
-- statement:
--   The P2 M Formalism LFunction Chain Parameters slope Lattice Data finrank pos  952bcff0eee0 construction uses the P2 M Formalism LFunction Chain Parameters slope Lattice Data finrank pos  952bcff0eee0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ExistsNsmulMem.lean#L235-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/ExistsNsmulMem.lean#L235-L236

import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_d0.hex_be.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DualPl
import Definitions.hex_66.hex_4c.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedMeanLemmaNeedsDegree
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.slopeLatticeData
open Formalism.HN Formalism.HermitianLatticesTheory
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι]
  [DecidableEq ι]

theorem P2M_Formalism_LFunctionChainParameters_slopeLatticeData_finrank_pos__952bcff0eee0 : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by sorry

alias «Formalism».«LFunctionChainParameters».«slopeLatticeData».«finrank_pos'» := P2M_Formalism_LFunctionChainParameters_slopeLatticeData_finrank_pos__952bcff0eee0
