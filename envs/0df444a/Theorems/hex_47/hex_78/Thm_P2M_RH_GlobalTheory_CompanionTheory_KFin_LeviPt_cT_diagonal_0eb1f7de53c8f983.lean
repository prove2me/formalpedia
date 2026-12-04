-- Prove2me | Theorems.hex_47.hex_78.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_diagonal_0eb1f7de53c8f983
-- name    : P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_diagonal_0eb1f7de53c8f983
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:58:05.273538+00:00
-- url     : https://prove2.me/theorems/4778aec7-8c82-5a30-8f86-7dffc2803715
-- title:
--   P2 M RH Global Theory Companion Theory KFin Levi Pt c T diagonal 0eb1f7de53c8f983: P2 M RH Global Theory Companion Theory KFin Levi Pt c T diagonal 0eb1f7de53c8f983
-- statement:
--   The P2 M RH Global Theory Companion Theory KFin Levi Pt c T diagonal 0eb1f7de53c8f983 construction uses the P2 M RH Global Theory Companion Theory KFin Levi Pt c T diagonal 0eb1f7de53c8f983 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L25-L30

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet CompanionTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.LeviPt
variable {K : Type} [CommRing K] (c : K →+* K)

theorem P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_diagonal_0eb1f7de53c8f983 {m : Type} [DecidableEq m] (d : m → K) :
    cT c (diagonal d) = diagonal (fun i => c (d i)) := by sorry

alias «GlobalTheory».«CompanionTheory».«KFin».«LeviPt».«cT_diagonal» := P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_cT_diagonal_0eb1f7de53c8f983
