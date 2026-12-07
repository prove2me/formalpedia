-- Prove2me | Theorems.hex_1e.hex_d7.Thm_GlobalTheory_OrbitArchSlope_exists_sb_ne_zero
-- name    : GlobalTheory.OrbitArchSlope.exists_sb_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:01:50.660053+00:00
-- url     : https://prove2.me/theorems/1ed7d29e-85b1-5fba-aea6-96c1de139570
-- title:
--   Orbit Arch Slope: exists sb ne zero
-- statement:
--   The Orbit Arch Slope construction uses the exists sb ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDerivativeSchwartz.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLineDerivativeSchwartz.lean#L12-L21

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_15.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ImportsExtra
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory GlobalTheory.OrbitArchSlope

theorem GlobalTheory.OrbitArchSlope.exists_sb_ne_zero (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] :
    ∃ g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F), ∃ y, g y ≠ 0 := by sorry
