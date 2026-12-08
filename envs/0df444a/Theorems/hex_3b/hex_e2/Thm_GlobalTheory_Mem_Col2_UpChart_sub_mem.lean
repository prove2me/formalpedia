-- Prove2me | Theorems.hex_3b.hex_e2.Thm_GlobalTheory_Mem_Col2_UpChart_sub_mem
-- name    : GlobalTheory.Mem.Col2.UpChart.sub_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:20:40.086031+00:00
-- url     : https://prove2.me/theorems/3be2720a-2c30-5654-9b3a-8bd7680baa2d
-- title:
--   Up Chart: sub mem
-- statement:
--   The Up Chart construction uses the sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvSmulMem.lean#L262-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvSmulMem.lean#L262-L277

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetFramesInvariantRationalUnitary
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_cb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpKeepsChart
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNotMemConjMem
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLOneEqDual
import Definitions.hex_2c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMapMulMapMulCancelComplexEmbedding
import Definitions.hex_88.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGamMemUJ
import Definitions.hex_08.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CosetInMvUp
import Definitions.hex_1f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvSmulMem
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.UpChart
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Col2.UpChart.sub_mem (hI : I.Ok) (hP : TC.Pins B X) (l : I.Laws) (Z : TC.Later B (I.cols l)) (u : B.Word) (a : I.ι) (i : ℕ) (hi : i ≤ B.R.m)
    (L : LevelCompatibleLattices (D := (I.rec7 l Z)) (I.fm l u a) (B.T u) (I.resT l u a) i hi fun c => latCrd (I.rec7 l Z) i hi (I.latAt u a i c))
    (hL : I.IdL l Z u a i hi L) (v : (I.atT l u a).vT) (c : (I.stp u a i).Cl)
    (z : LdG (I.rec7 l Z) i hi (latCrd (I.rec7 l Z) i hi (I.latAt u a i c)))
    (x : ((I.atIn u a).A i).N c.1 ((I.stp u a i).rep c)) (hx : Submodule.Quotient.mk x = L.pr v c z) :
    @HSub.hSub (Sp B.fields.E (B.R.N i)) (Sp B.fields.E (B.R.N i)) _ _ z.1 x.1 ∈ v.1.asIdeal • Formalism.HermitianLatticesTheory.dual (hStd B.host.E (B.R.N i)) ((I.stp u a i).rep c).1.1.deco.1.L := by sorry
