-- Prove2me | Theorems.hex_2c.hex_66.Thm_P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_inclR_466520ea5aedb932
-- name    : P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_inclR_466520ea5aedb932
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:57:37.054152+00:00
-- url     : https://prove2.me/theorems/2c6684c2-5e8b-5f00-a222-d1663b26083a
-- title:
--   P2 M RH Global Theory Companion Theory KFin Levi Pt sig R incl R 466520ea5aedb932: P2 M RH Global Theory Companion Theory KFin Levi Pt sig R incl R 466520ea5aedb932
-- statement:
--   The P2 M RH Global Theory Companion Theory KFin Levi Pt sig R incl R 466520ea5aedb932 construction uses the P2 M RH Global Theory Companion Theory KFin Levi Pt sig R incl R 466520ea5aedb932 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L247-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean#L247-L249

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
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

theorem P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_inclR_466520ea5aedb932 {F E : Type} [Field F] [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
    (σ : E →ₐ[F] E) (e : E) : sigR A σ (inclR A e) = inclR A (σ e) := by sorry

alias «GlobalTheory».«CompanionTheory».«KFin».«LeviPt».«sigR_inclR» := P2M_RH_GlobalTheory_CompanionTheory_KFin_LeviPt_sigR_inclR_466520ea5aedb932
