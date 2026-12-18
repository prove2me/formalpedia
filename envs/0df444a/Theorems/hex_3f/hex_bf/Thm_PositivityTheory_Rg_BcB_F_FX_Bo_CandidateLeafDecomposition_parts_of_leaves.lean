-- Prove2me | Theorems.hex_3f.hex_bf.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_CandidateLeafDecomposition_parts_of_leaves
-- name    : PositivityTheory.Rg.BcB.F.FX.Bo.CandidateLeafDecomposition.parts_of_leaves
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:03:06.350399+00:00
-- url     : https://prove2.me/theorems/3fbfb8b0-a615-5f87-9ac6-4789f8893148
-- title:
--   Candidate Leaf Decomposition: parts of leaves
-- statement:
--   The Candidate Leaf Decomposition construction uses the parts of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/CandParts.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/CandParts.lean#L32-L44

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_4b.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_CandParts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo PositivityTheory.Rg.BcB.F.FX.Bo.CandidateLeafDecomposition
open PositivityTheory.Rg.BcB.F
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.F.FX.Bo.CandidateLeafDecomposition.parts_of_leaves {N : ℕ} (t : Tr E N) (P : Pre E N) (Q : ∀ M : ℕ, Submodule ℂ (Sm E M) → Prop)
    (ht : TreeParts t P) (hl : t.AllLeaves fun M V => M = 0 ∨ Q M V) : ∀ j, Q (P.N j) (P.V j) := by sorry
