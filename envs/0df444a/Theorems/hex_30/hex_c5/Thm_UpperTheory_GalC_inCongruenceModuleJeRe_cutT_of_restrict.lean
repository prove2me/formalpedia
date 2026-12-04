-- Prove2me | Theorems.hex_30.hex_c5.Thm_UpperTheory_GalC_inCongruenceModuleJeRe_cutT_of_restrict
-- name    : UpperTheory.GalC.inCongruenceModuleJeRe_cutT_of_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:15:40.257439+00:00
-- url     : https://prove2.me/theorems/30c51ea8-941c-5350-a69f-59b860a8cfbe
-- title:
--   Gal C: in Congruence Module Je Re cut T of restrict
-- statement:
--   The Gal C construction uses the in Congruence Module Je Re cut T of restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/HeckeGaloisCriteria/InCongruenceModuleJeReCutTOfRestrict.lean#L22-L27

import Definitions.hex_dc.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_ActEqZeroOfQK
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_40.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_InCongruenceModuleJeReCutTOfRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices Formalism Formalism.BasicNotions Formalism.MainNotions.N UpperTheory.GalC.Alg
variable {A X Γ : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Group Γ] {n r : ℕ}
  {T : Subalgebra A (X → A)} (S : Set X) {rep : X → (Γ →* GL (Fin n) A)}

theorem UpperTheory.GalC.inCongruenceModuleJeRe_cutT_of_restrict {π : S} {e s : X → Matrix (Fin n) (Fin n) A} (h : InMatrixCongruenceModule T rep π.1 e s) :
    InMatrixCongruenceModule (cutT T S) (fun y : S => rep y.1) π (fun y => e y.1) (fun y => s y.1) := by sorry
