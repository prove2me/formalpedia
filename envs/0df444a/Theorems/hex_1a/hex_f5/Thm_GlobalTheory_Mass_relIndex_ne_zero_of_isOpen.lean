-- Prove2me | Theorems.hex_1a.hex_f5.Thm_GlobalTheory_Mass_relIndex_ne_zero_of_isOpen
-- name    : GlobalTheory.Mass.relIndex_ne_zero_of_isOpen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:09:32.649377+00:00
-- url     : https://prove2.me/theorems/1af55ef4-1520-5e0b-89a2-33ad8c393e25
-- title:
--   Mass: rel Index ne zero of is Open
-- statement:
--   The Mass construction uses the rel Index ne zero of is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L119-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ClassMassEqSumOfBijective.lean#L119-L123

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG
open GlobalTheory GlobalTheory.Mass
variable {G : Type} [Group G]
variable {Γ K K' : Subgroup G}

theorem GlobalTheory.Mass.relIndex_ne_zero_of_isOpen [TopologicalSpace G] [IsTopologicalGroup G] (hK : IsCompact (K : Set G))
    (hK' : IsOpen (K' : Set G)) : K'.relIndex K ≠ 0 := by sorry
