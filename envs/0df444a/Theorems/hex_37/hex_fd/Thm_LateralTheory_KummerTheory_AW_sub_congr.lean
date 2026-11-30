-- Prove2me | Theorems.hex_37.hex_fd.Thm_LateralTheory_KummerTheory_AW_sub_congr
-- name    : LateralTheory.KummerTheory.AW.sub_congr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:19:07.831395+00:00
-- url     : https://prove2.me/theorems/37fd587c-4e5f-4d38-aaae-d242d5f27e56
-- title:
--   AW: sub congr
-- statement:
--   The AW construction uses the sub congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L184-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/CupAWCutEv.lean#L184-L186

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
variable {U : Scheme.{0}} {G : Type*} [AddCommGroup G]

theorem LateralTheory.KummerTheory.AW.sub_congr {A : Type*} {N : ℕ} (x : Sx E N U) (F : ∀ q : ℕ, Sx E q U → A) (p : ℕ) {q q' : ℕ} (e : q = q')
    (h : p + q ≤ N) : F q (x.sub p q h) = F q' (x.sub p q' (e ▸ h)) := by sorry
