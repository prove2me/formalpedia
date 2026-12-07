-- Prove2me | Theorems.hex_3f.hex_ff.Thm_UpperTheory_Gal_CertificateRingHomMap_pFinToHecke_of
-- name    : UpperTheory.Gal.CertificateRingHomMap.pFinToHecke_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:31.065658+00:00
-- url     : https://prove2.me/theorems/3fff372e-b872-5c6e-8c3f-1ed63665319b
-- title:
--   Certificate Ring Hom Map: p Fin To Hecke of
-- statement:
--   The Certificate Ring Hom Map construction uses the p Fin To Hecke of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PFinToHecke.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PFinToHecke.lean#L8-L32

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_fa.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InfPowConjDiagUnits
import Definitions.hex_5a.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PFinToHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open scoped Classical

theorem UpperTheory.Gal.CertificateRingHomMap.pFinToHecke_of :
    UpperTheory.Gal.CertificateRingHomMap.FinToHecke := by sorry
