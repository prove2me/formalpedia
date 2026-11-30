-- Prove2me | Theorems.hex_0b.hex_d9.Thm_GlobalTheory_CoverDS_TwistTypes_inCone_add
-- name    : GlobalTheory.CoverDS.TwistTypes.inCone_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:58:43.114903+00:00
-- url     : https://prove2.me/theorems/0bd93f07-0287-5fdf-97f6-7c53a193a67b
-- title:
--   Twist Types: in Cone add
-- statement:
--   The Twist Types construction uses the in Cone add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HasDiscreteSeriesKTypesOfSqrtDetTwist.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HasDiscreteSeriesKTypesOfSqrtDetTwist.lean#L81-L88

import Mathlib
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_be.hex_b6.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsOfIsDSPar_d132f62b44ede5bc
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_87.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KStableSubmoduleEqTopOfHighestWeightLeStatement
import Definitions.hex_b0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HasDiscreteSeriesKTypesOfSqrtDetTwist
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta Matrix GlobalTheory.RealPar GlobalTheory.CoverDS
open GlobalTheory.IndefiniteRowSideFullHecke.IsotypicSignedParameters (SignedPar IsDSPar)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin IsKStableOn IsWtOn IsKTypeOf IsDS IsSqIntOn UJset)
noncomputable section
open GlobalTheory GlobalTheory.CoverDS GlobalTheory.CoverDS.TwistTypes
variable {p q : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CoverDS.TwistTypes.inCone_add {lam μ : Ix p q → ℚ} (c : ℚ) (h : InCone lam fun a => μ a - c) :
    InCone (fun a => lam a + c) μ := by sorry
