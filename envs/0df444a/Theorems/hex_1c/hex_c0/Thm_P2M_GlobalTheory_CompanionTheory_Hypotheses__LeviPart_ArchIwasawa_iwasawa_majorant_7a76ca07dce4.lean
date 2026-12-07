-- Prove2me | Theorems.hex_1c.hex_c0.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_iwasawa_majorant_7a76ca07dce4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_iwasawa_majorant_7a76ca07dce4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:06:39.568484+00:00
-- url     : https://prove2.me/theorems/1cc0f0c1-051c-5221-b866-6ca6d167a46e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa iwasawa majorant 7a76ca07dce4: P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa iwasawa majorant 7a76ca07dc
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa iwasawa majorant 7a76ca07dce4 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Arch Iwasawa iwasawa majorant 7a76ca07dce4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MinimalParabolicUnipotentLeviDecomp.lean#L21-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MinimalParabolicUnipotentLeviDecomp.lean#L21-L72

import Mathlib
import Definitions.hex_8e.hex_22.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsKInfEqMul
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_5a.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MinimalParabolicUnipotentLeviDecomp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ComplexOrder
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.ArchIwasawa

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_iwasawa_majorant_7a76ca07dce4 (n r : ℕ) (J P : Matrix (Fin n) (Fin n) ℂ) (X Y : Matrix (Fin n) (Fin r) ℂ)
    (hJ : J.IsHermitian) (hJu : IsUnit J.det) (hXX : Xᴴ * J * X = 0) (hXY : Xᴴ * J * Y = 1) (hP : P.PosDef)
    (hPJ : P * J⁻¹ * P = J) (g : Matrix (Fin n) (Fin n) ℂ) (hg : gᴴ * J * g = J) :
    ∃ p k : Matrix (Fin n) (Fin n) ℂ, pᴴ * J * p = J ∧ kᴴ * J * k = J ∧ kᴴ * P * k = P ∧
      g = p * k ∧ ∃ B : Matrix (Fin r) (Fin r) ℂ, B.BlockTriangular id ∧ p * X = X * B := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«ArchIwasawa».«iwasawa_majorant» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_ArchIwasawa_iwasawa_majorant_7a76ca07dce4
