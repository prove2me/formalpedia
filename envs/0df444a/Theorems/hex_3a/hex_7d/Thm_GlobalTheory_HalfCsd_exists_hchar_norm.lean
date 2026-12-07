-- Prove2me | Theorems.hex_3a.hex_7d.Thm_GlobalTheory_HalfCsd_exists_hchar_norm
-- name    : GlobalTheory.HalfCsd.exists_hchar_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:31.672906+00:00
-- url     : https://prove2.me/theorems/3a7de56a-6e7a-54c7-8ddc-11d6a5f4758f
-- title:
--   Half Csd: exists hchar norm
-- statement:
--   The Half Csd construction uses the exists hchar norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateSymplecticCharacterExists.lean#L67-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateSymplecticCharacterExists.lean#L67-L140

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_dc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterRestriction
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterOfIdeleClass
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateSymplecticCharacterExists
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CuspRep
noncomputable section
open GlobalTheory GlobalTheory.HalfCsd
open Formalism.L2.Host (HChar infDiag upF etaInf)

theorem GlobalTheory.HalfCsd.exists_hchar_norm {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (hcm : IsCMExt F E σ) (c : E ≃+* E) (hc : ∀ x, σ x = c x) {η : (AF F)ˣ →* Circle} (hη : IsEta F E η) :
    ∃ H : HChar E, H.IsUnitary ∧ (∀ u, H.1 (finId E u) * H.1 (finId E (Units.map (conjFin c).toMonoidHom u)) = 1) ∧
      (∀ k : Eˣ, H.inf k * H.inf (Units.map c.toMonoidHom k) = 1) ∧
      ∀ a : Fˣ, H.inf (upF F a) = Circle.toUnits (η (infDiag a)) := by sorry
