-- Prove2me | Theorems.hex_46.hex_fd.Thm_GlobalTheory_Triple_Model_del_val
-- name    : GlobalTheory.Triple.Model.del_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:11:10.071464+00:00
-- url     : https://prove2.me/theorems/46fd4eba-5413-5de8-96a8-08ec19ccf7fb
-- title:
--   Model: del val
-- statement:
--   The Model construction uses the del val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCharsOfReading.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCharsOfReading.lean#L105-L108

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple GlobalTheory.Triple.Model
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open scoped TensorProduct
variable {D : D7}
variable (D) (C : CharFrame D) {art : Ideles D.host.E →* Gab D.host.E D.nd.Om} (ha : IsGlobalArtin art) (hC : ValLL0 D C)
  (hs : ∀ x : ↥D.LL0, star (x : D.what₂.LL) ∈ D.LL0)
include hC

theorem GlobalTheory.Triple.Model.del_val (l : ℕ) : (C.delAt l).ValuesIn 0 (embLL0 D) := by sorry
