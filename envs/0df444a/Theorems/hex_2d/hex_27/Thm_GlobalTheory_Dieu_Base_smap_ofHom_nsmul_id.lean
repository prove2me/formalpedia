-- Prove2me | Theorems.hex_2d.hex_27.Thm_GlobalTheory_Dieu_Base_smap_ofHom_nsmul_id
-- name    : GlobalTheory.Dieu.Base.smap_ofHom_nsmul_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:11:49.184157+00:00
-- url     : https://prove2.me/theorems/2d2764ed-ac84-58d4-9e36-eea919725d01
-- title:
--   Base: smap of Hom nsmul id
-- statement:
--   The Base construction uses the smap of Hom nsmul id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVerschiebungOfDieudonneFunctorBase.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsVerschiebungOfDieudonneFunctorBase.lean#L49-L58

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_77.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVerschiebungOfDieudonneFunctorBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.Dieu
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
omit [CharP k p] [PerfectRing k p]

theorem GlobalTheory.Dieu.Base.smap_ofHom_nsmul_id {P : ∀ (k : Type) [CommRing k], PDivGroup p k → Prop} (B : Base p P)
    [CharP k p] [PerfectRing k p] (G : PDivGroup p k) (h : P k G) (n : ℕ) (m : B.M G h) :
    B.smap h h (SemiHom.ofHom (n • 𝟙 G)) m = n • m := by sorry
