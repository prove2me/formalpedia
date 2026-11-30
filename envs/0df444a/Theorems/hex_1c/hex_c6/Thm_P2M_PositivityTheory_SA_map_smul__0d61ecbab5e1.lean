-- Prove2me | Theorems.hex_1c.hex_c6.Thm_P2M_PositivityTheory_SA_map_smul__0d61ecbab5e1
-- name    : P2M_PositivityTheory_SA_map_smul__0d61ecbab5e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:21.192675+00:00
-- url     : https://prove2.me/theorems/1cc692bb-1eb8-5954-8395-8f486a88392e
-- title:
--   P2 M Positivity Theory SA map smul  0d61ecbab5e1: P2 M Positivity Theory SA map smul  0d61ecbab5e1
-- statement:
--   The P2 M Positivity Theory SA map smul  0d61ecbab5e1 construction uses the P2 M Positivity Theory SA map smul  0d61ecbab5e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/UnitaryDensity/Cayley.lean#L39-L40

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology

theorem P2M_PositivityTheory_SA_map_smul__0d61ecbab5e1 {K R m n : Type} [CommRing K] [CommRing R] (ι : K →+* R) (a : K) (A : Matrix m n K) :
    (a • A).map ι = ι a • A.map ι := by sorry

alias «PositivityTheory».«SA».«map_smul₀» := P2M_PositivityTheory_SA_map_smul__0d61ecbab5e1
