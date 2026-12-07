-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatAe.exists_hasSatGL_locRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:08.832114+00:00
-- url     : https://prove2.me/submissions/bf68afd2-c5c9-40a3-9e66-0a8d53f896c2

import Mathlib
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_ce.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyMemFixed
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_f4.hex_7c.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCT
import Definitions.hex_15.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestTail
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Theorems.hex_e4.hex_b3.Thm_GlobalTheory_CompanionTheory_SatAe_rank_cuspSub
import Theorems.hex_7f.hex_9d.Thm_GlobalTheory_CompanionTheory_SatAe_exists_scalar
import Theorems.hex_01.hex_b3.Thm_GlobalTheory_CompanionTheory_SatAe_exists_hasSatGL_of_scalar
import Theorems.hex_78.hex_88.Thm_GlobalTheory_CompanionTheory_SatAe_isBiSimple_locRep
import Theorems.hex_93.hex_75.Thm_Formalism_UG_Final_GLintComm
import Theorems.hex_0a.hex_2e.Thm_Formalism_UG_Final_HeckeCommGL
import Theorems.hex_3d.hex_61.Thm_GlobalTheory_CuspRep_CuspSub_exists_scalar
import Theorems.hex_89.hex_ca.Thm_GlobalTheory_CuspRep_CuspSub_isSmooth_locRep
import Theorems.hex_7c.hex_f8.Thm_GlobalTheory_LFun_HeckeScalar_exists_scalar
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_LFun_SatCompare_isOpen_isCompact_KGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.LFun.SatCompare GlobalTheory.LocGL GlobalTheory.WeylGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatAe
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
variable [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.SatAe
theorem _root_.solution (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E))
    (hs : GlobalTheory.LGrp.IsSpherical (π.locRep w) (KGL w a)) : ∃ B, HasSatGL w (π.locRep w) B :=
  exists_hasSatGL_of_scalar (fun h hh => exists_scalar (π.isSmooth_locRep w) (isOpen_isCompact_KGL w a).2
    (Final.GLintComm E w a) (Final.HeckeCommGL E w a ℂ) (isBiSimple_locRep π w) (rank_cuspSub π) h hh) hs
end GlobalTheory.CompanionTheory.SatAe
