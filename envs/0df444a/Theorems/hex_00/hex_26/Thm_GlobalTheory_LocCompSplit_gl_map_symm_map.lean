-- Prove2me | Theorems.hex_00.hex_26.Thm_GlobalTheory_LocCompSplit_gl_map_symm_map
-- name    : GlobalTheory.LocCompSplit.gl_map_symm_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:50:46.729486+00:00
-- url     : https://prove2.me/theorems/00266eaa-e23b-5bd0-b5a3-d389a61a5035
-- title:
--   Loc Comp Split: gl map symm map
-- statement:
--   The Loc Comp Split construction uses the gl map symm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceLocalComponentExistsUniqueClass.lean#L199-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceLocalComponentExistsUniqueClass.lean#L199-L202

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_a2.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteCosetsHeckeSetAtSplitPlaceOutsideLevel
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgHomEqOrConj
import Definitions.hex_14.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplEquiv
import Definitions.hex_ef.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompletionEquivUnique
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHomTrivOutsideLoc
import Definitions.hex_1a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfSupportedAtSplit
import Definitions.hex_fc.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteOfLocEqOne
import Definitions.hex_1e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CongOfLoc
import Definitions.hex_f1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceProjMemIntegersOfIntegral
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalCongInvMul
import Definitions.hex_5f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompactOpenCongr
import Definitions.hex_57.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongruenceLeOpenSubgroupGL
import Definitions.hex_31.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedNatCastAdicCompletionLeOne
import Definitions.hex_62.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalOfLevel
import Definitions.hex_1b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceLocalComponentExistsUniqueClass
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.LocCompSplit
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.LocCompSplit.gl_map_symm_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (i : A ≃+* B) (g : GL (Fin n) A) :
    Matrix.GeneralLinearGroup.map i.symm.toRingHom (Matrix.GeneralLinearGroup.map i.toRingHom g) = g := by sorry
