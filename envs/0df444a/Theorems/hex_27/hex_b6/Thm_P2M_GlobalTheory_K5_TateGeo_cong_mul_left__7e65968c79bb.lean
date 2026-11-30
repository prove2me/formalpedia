-- Prove2me | Theorems.hex_27.hex_b6.Thm_P2M_GlobalTheory_K5_TateGeo_cong_mul_left__7e65968c79bb
-- name    : P2M_GlobalTheory_K5_TateGeo_cong_mul_left__7e65968c79bb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:06:11.324455+00:00
-- url     : https://prove2.me/theorems/27b61f5e-b018-591d-ad5d-f529dc16ab18
-- title:
--   P2 M Global Theory K5 Tate Geo cong mul left  7e65968c79bb: P2 M Global Theory K5 Tate Geo cong mul left  7e65968c79bb
-- statement:
--   The P2 M Global Theory K5 Tate Geo cong mul left  7e65968c79bb construction uses the P2 M Global Theory K5 Tate Geo cong mul left  7e65968c79bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricH1ZetaSubOneKills.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GeometricH1ZetaSubOneKills.lean#L32-L35

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmallTracesSubgroupGaloisTowerTopStatement
import Definitions.hex_1c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximationStatement
import Definitions.hex_32.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricH1ZetaSubOneKills
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TateGeo
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem P2M_GlobalTheory_K5_TateGeo_cong_mul_left__7e65968c79bb {k : ℕ} {x y : Ω} (a : Ω) (ha : IsInt p a) (h : Cong p k x y) :
    Cong p k (a * x) (a * y) := by sorry

alias «GlobalTheory».«K5».«TateGeo».«cong_mul_left'» := P2M_GlobalTheory_K5_TateGeo_cong_mul_left__7e65968c79bb
