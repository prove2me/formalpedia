-- Prove2me | Theorems.hex_11.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_InertOpen_continuous_toAb__b88c99806e28
-- name    : P2M_GlobalTheory_CompanionTheory_InertOpen_continuous_toAb__b88c99806e28
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:42:36.6165+00:00
-- url     : https://prove2.me/theorems/1140f884-af09-530c-99ef-1a9ba2991aa9
-- title:
--   P2 M Global Theory Companion Theory Inert Open continuous to Ab  b88c99806e28: P2 M Global Theory Companion Theory Inert Open continuous to Ab  b88c99806e28
-- statement:
--   The P2 M Global Theory Companion Theory Inert Open continuous to Ab  b88c99806e28 construction uses the P2 M Global Theory Companion Theory Inert Open continuous to Ab  b88c99806e28 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisOpenSubgroupLocalUnits.lean#L67-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisOpenSubgroupLocalUnits.lean#L67-L67

import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_20.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisOpenSubgroupLocalUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertOpen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]

theorem P2M_GlobalTheory_CompanionTheory_InertOpen_continuous_toAb__b88c99806e28 : Continuous (toAb E Ω) := by sorry

alias «GlobalTheory».«CompanionTheory».«InertOpen».«continuous_toAb'» := P2M_GlobalTheory_CompanionTheory_InertOpen_continuous_toAb__b88c99806e28
