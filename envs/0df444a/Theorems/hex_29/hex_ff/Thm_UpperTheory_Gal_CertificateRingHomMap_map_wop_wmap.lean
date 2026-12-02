-- Prove2me | Theorems.hex_29.hex_ff.Thm_UpperTheory_Gal_CertificateRingHomMap_map_wop_wmap
-- name    : UpperTheory.Gal.CertificateRingHomMap.map_wop_wmap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:19.77363+00:00
-- url     : https://prove2.me/theorems/29ffbd00-0d5d-5a92-96db-5b40352d4deb
-- title:
--   Certificate Ring Hom Map: map wop wmap
-- statement:
--   The Certificate Ring Hom Map construction uses the map wop wmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ProjectiveAutomorphicHecke/MapWopWmap.lean#L49-L55

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_MapWopWmap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Gal UpperTheory.Gal.CertificateRingHomMap
open Module
universe u v
variable {F A J : Type*} [CommSemiring F] [Semiring A] [Algebra F A]

theorem UpperTheory.Gal.CertificateRingHomMap.map_wop_wmap {K B : Type*} [CommSemiring K] [Semiring B] [Algebra K B] (f : F →+* K) (g : A →+* B)
    (hg : ∀ c, g (algebraMap F A c) = algebraMap K B (f c)) (T : J → A) (t : List J →₀ F) :
    g (wop T t) = wop (fun j => g (T j)) (wmap f t) := by sorry
