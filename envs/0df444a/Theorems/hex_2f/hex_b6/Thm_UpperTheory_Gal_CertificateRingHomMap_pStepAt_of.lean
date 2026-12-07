-- Prove2me | Theorems.hex_2f.hex_b6.Thm_UpperTheory_Gal_CertificateRingHomMap_pStepAt_of
-- name    : UpperTheory.Gal.CertificateRingHomMap.pStepAt_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:46:34.891791+00:00
-- url     : https://prove2.me/theorems/2fb6b5cd-e8e7-575c-9361-2d8f353afcee
-- title:
--   Certificate Ring Hom Map: p Step At of
-- statement:
--   The Certificate Ring Hom Map construction uses the p Step At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PStepAt.lean#L120-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/PStepAt.lean#L120-L160

import Mathlib
import Definitions.hex_28.hex_a4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_CentralEig2
import Definitions.hex_2d.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PStepAt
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
noncomputable section
open UpperTheory.Gal.CertificateRingHomMap.LevelShrinking

theorem UpperTheory.Gal.CertificateRingHomMap.pStepAt_of :
    UpperTheory.Gal.CertificateRingHomMap.LocAdj → UpperTheory.Gal.CertificateRingHomMap.LocComm → UpperTheory.Gal.CertificateRingHomMap.OfUBij → UpperTheory.Gal.CertificateRingHomMap.StepAt := by sorry
