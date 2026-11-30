-- Prove2me | Theorems.hex_02.hex_5f.Thm_P2M_LateralTheory_KummerTheory_ConeAlgPf_leib__ae7830d86306
-- name    : P2M_LateralTheory_KummerTheory_ConeAlgPf_leib__ae7830d86306
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:27:00.369206+00:00
-- url     : https://prove2.me/theorems/025f00a6-500e-5d42-8d91-85e74bb95dfb
-- title:
--   P2 M Lateral Theory Kummer Theory Cone Alg Pf leib  ae7830d86306: P2 M Lateral Theory Kummer Theory Cone Alg Pf leib  ae7830d86306
-- statement:
--   The P2 M Lateral Theory Kummer Theory Cone Alg Pf leib  ae7830d86306 construction uses the P2 M Lateral Theory Kummer Theory Cone Alg Pf leib  ae7830d86306 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L28-L32

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]

theorem P2M_LateralTheory_KummerTheory_ConeAlgPf_leib__ae7830d86306 {I J K : Cx Λ} (μ : Pair I J K) (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) (a : Sec (I.X s) U)
    (b : Sec (J.X t) U) (ha : Sec.map (I.d s (s + 1)) a = 0) (t' w' : ℤ) (ht : t + 1 = t') (hw : w + 1 = w') :
    Sec.map (K.d w w') (μ.mul U s t w h a b) = s.negOnePow • μ.mul U s t' w' (by omega) a (Sec.map (J.d t t') b) := by sorry

alias «LateralTheory».«KummerTheory».«ConeAlgPf».«leib'» := P2M_LateralTheory_KummerTheory_ConeAlgPf_leib__ae7830d86306
